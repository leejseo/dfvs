import FieldScan

/-! # Agreement of the two field scans with the dependent profile parser -/
namespace DFVS.Flat.ProfileParse
open Cslib.WordRAM FieldScan
open Slots (Words WritesIn)
open Induce (Mem)
open RamTicket (Outer parser parser_val unpack unpack_length read parse)

variable {w h b i j z : ℕ} {M N : Mem} {x : Outer h b}

def widths (x : Outer h b) := (unpack h x.1).1.map (·+1)
def sizes (x : Outer h b) := (unpack (h+b) x.2).1.map (·+0)

theorem widths_length (x : Outer h b) : (widths x).length ≤ h := by
  rw [widths,List.length_map]
  exact unpack_length _ _

theorem sizes_length (x : Outer h b) : (sizes x).length ≤ h+b := by
  rw [sizes,List.length_map]
  exact unpack_length _ _

open Finset in
theorem read_sum (d : ℕ) (L : List ℕ) :
    ∑ k ∈ Icc 1 L.length, read d L k = (L.map (·+d)).sum := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L x ih =>
    rw [List.length_append,List.length_singleton,upto_succ,List.map_append,
      List.sum_append,← ih]
    congr 1
    · refine sum_congr rfl ?_
      intro k hk
      have e := mem_Icc.mp hk
      have a : 1 ≤ k ∧ k ≤ (L++[x]).length := by simp; omega
      rw [RamTicket.read,RamTicket.read,dif_pos e,dif_pos a,List.getElem_append_left (by omega)]
    · have a : 1 ≤ L.length+1 ∧ L.length+1 ≤ (L++[x]).length := by simp
      rw [RamTicket.read,dif_pos a,List.getElem_append_right (by omega)]
      simp

theorem agrees (x : Outer h b) :
    (parser x).val.isSome = decide ((widths x).sum = h ∧
      (sizes x).length = (widths x).length ∧ (sizes x).sum ≤ b) := by
  rw [parser_val]
  simp only [RamTicket.parseOuter,parse,widths,sizes,List.length_map]
  have hl := unpack_length h x.1
  by_cases len : (unpack (h+b) x.2).1.length = (unpack h x.1).1.length
  · have es := read_sum 0 (unpack (h+b) x.2).1
    rw [len] at es
    simp only [hl,len,es,read_sum,true_and]
    split <;> rename_i hz <;> simp only [hz,true_and,decide_true,decide_false,Option.isSome_some,Option.isSome_none]
  simp [len]

/-- On acceptance these are exactly the H one-based cells of the
width and deletion arrays, without reading beyond the occupied prefix. -/
structure Rows (N : Mem) (j z : ℕ) (p : Profile h b) : Prop where
  width : ∀ k, 1 ≤ k → k ≤ p.H → N (j+(k-1)) = p.w k
  size : ∀ k, 1 ≤ k → k ≤ p.H → N (z+(k-1)) = p.z k

private theorem row_word {L : List ℕ} {d k : ℕ}
    (hl : Block.HoldsList j (L.map (·+d)) N) (lo : 1 ≤ k) (hi : k ≤ L.length) :
    N (j+(k-1)) = read d L k := by
  rw [hl.get (k-1) (by rw [List.length_map]; omega),RamTicket.read,dif_pos ⟨lo,hi⟩,List.getElem_map]

theorem accepted (a : Block.HoldsList j (widths x) N)
    (c : Block.HoldsList z (sizes x) N) {p : Profile h b} (hit : (parser x).val = some p) :
    (widths x).length = p.H ∧ (sizes x).length = p.H ∧ Rows N j z p := by
  simp only [parser_val,RamTicket.parseOuter,parse] at hit
  split at hit
  next hx =>
    cases hit
    simp only [widths,sizes,List.length_map]
    exact ⟨trivial,hx.2.1,fun _ lo hi => row_word a lo hi,
      fun _ lo hi => row_word c lo (hi.trans hx.2.1.ge)⟩
  contradiction

def entry (M : Mem) (h b i j z : ℕ) : Bank := ⟨M,h,b,i,z,j,1,0,1,0,0,0,0,0⟩
def cost (h b : ℕ) := 10*(2*h+b)+19

theorem cost_le (x : Outer h b) : cost h b ≤ 5*(parser x).time := by
  simp only [cost,RamTicket.parser,Indexed.Code.time_bind,RamTicket.parseBits_time]
  omega

structure Parsed (w i j z : ℕ) (M N : Mem) (x : Outer h b) : Prop where
  words : Words w N
  frame : WritesIn M N j (z+(h+b))
  left : Block.HoldsList j (widths x) N
  right : Block.HoldsList z (sizes x) N
  initial : (entry M h b i j z).data.Bounded w
  trace : ∃ a p n, a.mem = N ∧ a.count = (widths x).length ∧ a.r = (sizes x).length ∧
    a.total = (widths x).sum ∧ a.s = (sizes x).sum ∧ n+1 ≤ cost h b ∧
    Run w 0 (entry M h b i j z) p a n ∧
    step w program (a.atPC p) = .halt (parser x).val.isSome.toNat

theorem Parsed.halt (ht : Parsed w i j z M N x) :
    ∃ t ≤ cost h b, run w program (cost h b) ((entry M h b i j z).atPC 0) =
      some ((parser x).val.isSome.toNat,t) := by
  obtain ⟨a,p,n,_,_,_,_,_,hp,go,done⟩ := ht.trace
  exact ⟨n+1,hp,run_mono (Executes.of_runs go (Executes.halt done)).run_eq hp⟩

theorem Parsed.rows (ht : Parsed w i j z M N x) {p : Profile h b}
    (hit : (parser x).val = some p) : Rows N j z p :=
  (accepted ht.left ht.right hit).2.2

theorem bounded (hm : Words w M) (hij : i+2 ≤ j) (hjz : j+h ≤ z)
    (hf : Fits w (z+(h+b)+1)) :
    (entry M h b i j z).data.Bounded w := by
  refine ⟨?_,hm⟩
  intro a
  fin_cases a <;> apply hf.of_le <;> simp [entry,Bank.data] <;> omega

set_option maxHeartbeats 700000 in
theorem execute (hm : Words w M) (hij : i+2 ≤ j) (hjz : j+h ≤ z)
    (hf : Fits w (z+(h+b)+1))
    (hx : Block.HoldsList i [x.1.val,x.2.val] M) : ∃ N, Parsed w i j z M N x := by
  obtain ⟨h₁,h₂,_⟩ := (Block.holdsList_cons_iff.mp hx).imp_right Block.holdsList_cons_iff.mp
  have init := bounded hm hij hjz hf
  have fi : Fits w (i+1) := hf.of_le (by omega)
  have fx : Fits w x.1.val := h₁ ▸ hm i
  have fy : Fits w x.2.val := h₂ ▸ hm (i+1)
  have first := load (w := w) (entry M h b i j z)
  change Run w 0 (entry M h b i j z) 1 ⟨M,h,b,i,z,j,1,M i,1,0,0,0,0,0⟩ 1 at first
  rw [h₁] at first
  obtain ⟨A,a,t,y,l,lt,go⟩ :=
    scan (M := M) (h := h) (b := b) (i := i) (z := z) (j := j) (d := 1)
      (x := 1) (r := 0) (s := 0) (u := 0) (v := 0) (y := 0)
      le_rfl x.1.isLt fx (hf.of_le (by omega)) (hf.of_le (by omega)) (hf.of_le (by omega))
  simp only [emit_start,zero_add] at go l
  let L := widths x
  let R := sizes x
  have ll : L.length ≤ h := widths_length x
  have rl : R.length ≤ h+b := sizes_length x
  let firstEnd : Bank := ⟨A,h,b,i,z,j+L.length,1,0,a,L.length,L.sum,0,0,y⟩
  have changeMode : Run w 1 firstEnd 1
      ⟨A,h,b,i+1,z,z,0,A (i+1),0,0,0,L.length,L.sum,y⟩ 12 :=
    switch firstEnd rfl rfl fi
  rw [l.away _ (.inl (by omega)),h₂] at changeMode
  obtain ⟨N,c,r,m,k,lr,stop⟩ :=
    scan (M := A) (h := h) (b := b) (i := i+1) (z := z) (j := z) (d := 0)
      (x := 0) (r := 0) (s := 0) (u := L.length) (v := L.sum) (y := y)
      (Nat.zero_le _) x.2.isLt fy (hf.of_le (by omega)) (hf.of_le (by omega)) (hf.of_le (by omega))
  simp only [emit_start,zero_add] at stop k
  let final : Bank := ⟨N,h,b,i+1,z,z+R.length,0,0,c,R.length,R.sum,L.length,L.sum,m⟩
  obtain ⟨p,q,le,finish,done⟩ := verify (w := w) final rfl rfl
  have tr := (((first.trans go).trans changeMode).trans stop).trans finish
  have wn : Words w N := (Runs.bounded tr init).2
  change Induce.Writes M j L A at l
  change Induce.Writes A z R N at k
  have fr : WritesIn M N j (z+(h+b)) := by
    intro u hu
    exact (k.away u (by omega)).trans (l.away u (by omega))
  have keep : Block.HoldsList j L N :=
    l.held.frame (fun u _ r => k.away u (.inl (by omega)))
  have ok : final.ok = (parser x).val.isSome := (agrees x).symm
  rw [ok] at done
  exact ⟨N,wn,fr,keep,k.held,init,final,p,_,rfl,rfl,rfl,rfl,rfl,
    show 1+t+12+r+q+1 ≤ cost h b by unfold cost; omega,tr,done⟩

end DFVS.Flat.ProfileParse
