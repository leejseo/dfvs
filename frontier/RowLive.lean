import RowOrder

/-! # Controller and scalar processor on one memory

At a port the scalar processor reads the designated arguments from the
controller. It writes its result at the current address. The controller
then advances that register using the next standard instruction.
-/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (Words)
open RadixStep (Request)

variable {h b w p q l t u j k : ℕ} {x y z : Bank} {L : List Request}
  {M N P : Mem} {c : Cache} {g : Input h b}

inductive Trace (w : ℕ) (c : Cache) :
    Mem → ℕ → ℕ → Bank → Mem → ℕ → ℕ → Bank → ℕ → Prop where
  | steps {M : Mem} {j p q t : ℕ} {x y : Bank} (go : Quiet w c M j p x q y t) :
      Trace w c M j p x M j q y t
  | issue {M : Mem} {j p : ℕ} {x : Bank} {r : Request}
      (sig : signal x p = some r)
      (write : RadixStep.Written w j M r)
      (inc : let N := Function.update M j r.maximum
             Next w program (x.atPC c N j p) (x.atPC c N (j+1) (p+1))) :
      Trace w c M j p x (Function.update M j r.maximum) (j+1) (p+1) x (r.cost+1)
  | seq {M N P : Mem} {j k e p q l t u : ℕ} {x y z : Bank}
      (a : Trace w c M j p x N k q y t) (b : Trace w c N k q y P e l z u) :
      Trace w c M j p x P e l z (t+u)

theorem rows_kept (rows : g.rows M) (hz : g.base ≤ g.z)
    {K : List ℕ} (fr : Writes M j K N) (hj : j+K.length ≤ g.base) :
    g.rows N := by
  constructor
  · intro i lo hi
    rw [fr.away _ (.inr (by omega)),rows.width _ lo hi]
  intro i lo hi
  rw [fr.away _ (.inr (by omega)),rows.size _ lo hi]

theorem unique {K : List ℕ} (a : Writes M j K N) (b : Writes M j K P) : N = P := by
  funext i
  by_cases out : i < j ∨ j+K.length ≤ i
  · exact (a.away _ out).trans (b.away _ out).symm
  have hi : i-j < K.length := by omega
  simpa only [Nat.add_sub_of_le (show j ≤ i by omega)] using
    (a.held.get _ hi).trans (b.held.get _ hi).symm

theorem Path.realize (path : Path g p x q y L t) (hm : Words g.w M)
    (rows : g.rows M) (hz : g.base ≤ g.z) (sep : j+L.length ≤ g.base)
    (hv : ∀ r ∈ L, r.Valid h b) :
    ∃ N u, u ≤ t+RadixList.cost L ∧ Writes M j (L.map Request.maximum) N ∧ Words g.w N ∧
      Trace g.w g.cache M j p x N (j+L.length) q y u := by
  induction path generalizing j M with
  | go tr le =>
    exact ⟨M,_,le,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,hm,.steps (tr _ _ rows)⟩
  | @emit p x r sig =>
    have hf := g.fb.of_le (show j+1 ≤ g.base+g.p.H from sep.trans (Nat.le_add_right _ _))
    have write := RadixStep.execute g.hw hm (hf.of_le (Nat.le_succ _)) (hv r List.mem_cons_self)
    have fr : Writes M j [r.maximum] (Function.update M j r.maximum) := by
      refine ⟨Block.holdsList_cons_iff.mpr ⟨Function.update_self ..,Block.holdsList_nil _ _⟩,?_⟩
      intro i hi
      change i < j ∨ j+1 ≤ i at hi
      exact Function.update_of_ne (by omega) _ _
    exact ⟨_,r.cost+1,by simp [RadixList.cost,add_comm],fr,write.words,
      .issue sig write (dispatch _ _ _ _ sig hf)⟩
  | @join p q l t u n x y z A B a b le ha hb =>
    rw [List.length_append] at sep
    obtain ⟨P,s,hs,fr,wp,tr⟩ := ha (j := j) hm rows (by omega)
      (fun r hr => hv _ (List.mem_append_left _ hr))
    have rp := rows_kept rows hz fr (by rw [List.length_map]; omega)
    obtain ⟨N,d,hd,fr',wn,tr'⟩ := hb (j := j+A.length) wp rp (by omega)
      (fun r hr => hv _ (List.mem_append_right _ hr))
    rw [List.length_append,← add_assoc,List.map_append,RadixList.cost_append]
    exact ⟨N,s+d,by omega,fr.append (by rw [List.length_map]; exact fr'),wn,tr.seq tr'⟩

def charge (p : Profile h b) := cost p + RadixList.cost (requests p)

structure Built (w j base z : ℕ) (M N : Mem) (p : Profile h b) : Prop where
  words : Words w N
  writes : Writes M j (TicketSupply.supply p).val N
  initial : ((entry h).data ⟨base,z,p.H,levels p.H,p.r⟩ M j).Bounded w
  trace : let c : Cache := ⟨base,z,p.H,levels p.H,p.r⟩
          let e := j+(TicketSupply.supply p).val.length
          ∃ y t, Trace w c M j 0 (entry h) N e 67 y t ∧ t+1 ≤ charge p ∧
            step w program (y.atPC c N e 67) = .halt e

theorem initial (g : Input h b) (hm : Words g.w M) (hj : j ≤ g.base) :
    ((entry h).data g.cache M j).Bounded g.w := by
  have fr : Fits g.w g.p.r :=
    (g.period (Nat.sub_le (levels g.p.H) 1)).of_le (offset_lt _ _).le
  have fi := g.fb.of_le (show j ≤ g.base+g.p.H by omega)
  have fz := g.fz.of_le (Nat.le_add_right g.z g.p.H)
  have fb := g.fb.of_le (Nat.le_add_right g.base g.p.H)
  refine ⟨?_,hm⟩
  intro i
  fin_cases i <;> first
    | exact fr
    | exact fi
    | exact fz
    | exact fb
    | exact g.level
    | exact g.layer le_rfl
    | apply RadixStep.small g.hw; simp [entry,Bank.data,Input.cache] <;> omega

theorem fill {base z : ℕ} {p : Profile h b}
    (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M) (fz : Fits w (z+p.H))
    (hz : base ≤ z) (rows : ProfileParse.Rows M base z p)
    (sep : j+(TicketSupply.supply p).val.length ≤ base) :
    ∃ N, Built w j base z M N p := by
  let g : Input h b := ⟨p,w,base,z,hw,fz.of_le (by omega),fz⟩
  obtain ⟨y,t,le,path⟩ := route g
  have map : (requests g.p).map Request.maximum = (TicketSupply.supply p).val := by
    rw [← order,RadixList.value]
  have len : (requests g.p).length = (TicketSupply.supply p).val.length :=
    (List.length_map (f := Request.maximum)).symm.trans (congrArg List.length map)
  obtain ⟨P,u,hu,fp,wp,go⟩ := path.realize (j := j) hm rows hz
    (by rw [len]; exact sep) (by rw [← order]; exact RadixList.valid _)
  rw [map] at fp
  rw [len] at go
  have hle : u+1 ≤ charge g.p := by unfold charge; omega
  exact ⟨P,wp,fp,initial g hm (by change j ≤ base; omega),y,u,go,hle,step_halt (i := 18) rfl⟩

theorem execute {base z : ℕ} {p : Profile h b}
    (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M) (fz : Fits w (z+p.H))
    (hz : base ≤ z) (rows : ProfileParse.Rows M base z p)
    (sep : j+(TicketSupply.supply p).val.length ≤ base)
    (fr : Writes M j (TicketSupply.supply p).val N) :
    Built w j base z M N p := by
  obtain ⟨P,tr⟩ := fill hw hm fz hz rows sep
  exact (unique tr.writes fr) ▸ tr

end DFVS.Flat.RowControl
