import TicketBackCode
import TicketClean

/-! # Restoration with the ticket-controller calls compiled away -/
namespace DFVS.Flat.TicketBack
open Cslib.WordRAM Link
open TicketPatch (R Code localWidth)
open Slots (Words width)
open WorkMemory (pair)
open Induce (Mem)
open Relocate (data left Reg)

variable {V : Type} [Fintype V] [DecidableEq V] {q K b pc n offset : ℕ}
    {key : V → ℕ} {G : Segment R} {A : Segment 64} {Q : Code}
    {T B C D E : Mem} {v : Data 48} {f : Reg 16} {s z : State 64} {y u : Data R}
    {H : Indexed.Data V} {X : Indexed.Mask V}

inductive Journey (key : V → ℕ) (q K : ℕ) (Q : Code) (G : Segment R) :
    State R → State R → ℕ → Prop where
  | code {s z : State R} {n : ℕ} (steps : Runs (W q K) Q s z n) :
      Journey key q K Q G s z n
  | call {H : Indexed.Data V} {X : Indexed.Mask V} {b : ℕ}
      {T : Mem} {F : TicketPatch.Reg} {s z : State R} {n : ℕ}
      (bound : (H.card X).val+b ≤ K)
      (run : TicketPatch.Trace (W q K) q K (H.card X).val b key H X T F Q G s z n) :
      Journey key q K Q G s z n
  | seq {s z u : State R} {n m : ℕ}
      (before : Journey key q K Q G s u n) (after : Journey key q K Q G u z m) :
      Journey key q K Q G s z (n+m)

def result (q : ℕ) (T C : Mem) (a : ℕ) (x : Data 64) : Data 64 :=
  ⟨(x.set 31 a).regs,pair (width q) T C⟩

omit [Fintype V] [DecidableEq V] in
theorem reply_eq (q : ℕ) (T C : Mem) (ans : Option (Indexed.Mask V)) (f : Reg 16) (v : Data 48) :
    data (left 48 f) (LinkTrial.reply q T C ans v) =
      result q T C (LinkTrial.bit ans) (data (left 48 f) v) := by
  refine Data.ext ?_ rfl
  exact ((left 48 f).set v.regs 31 (LinkTrial.bit ans)).symm

theorem result_bound (req : LinkTrial.Service q key H X b T B C v)
    (hs : (data (left 48 f) v).Bounded (width q+1)) :
    (result q T C (LinkTrial.bit (H.disjoint X b).val) (data (left 48 f) v)).Bounded
      (width q+1) := by
  constructor
  · intro i
    by_cases e : i = 31
    · rw [e]
      simp only [result,Data.set_regs,Function.update_self,LinkTrial.bit]
      exact (show Fits (width q+1) 1 from Nat.one_lt_two_pow (by omega)).of_le (Bool.toNat_le _)
    simpa only [result,Data.set_regs,Function.update_of_ne e] using hs.1 i
  · intro i
    change Fits (width q+1) (pair (width q) T C i)
    by_cases lo : Fits (width q) i
    · rw [WorkMemory.low lo]
      have h : Fits (width q+1) (v.mem i) := hs.2 i
      rwa [req.mem,WorkMemory.low lo] at h
    unfold Fits at lo
    rw [pair,if_neg lo]
    exact (req.work.ready.words _).mono (Nat.le_succ _)

theorem Placed.submit (atPC : Placed Q pc A offset G)
    (pos : (A.code 0)[offset]? = some (.halt 0))
    (a : Aligned q K D (data (left 48 f) v) y) (eq : f 3 = K) :
    ∃ l, Runs (W q K) Q ⟨loc (pc+1) offset,y⟩ ⟨site pc A,l⟩ 3 ∧
      l.regs 64 = K ∧ TicketPatch.projects l v ∧
      l.mem = pair (localWidth q K+1) v.mem D ∧
      ∀ j : Fin 64, l.regs (Fin.castAdd 232 j) = (data (left 48 f) v).regs j := by
  let x := data (left 48 f) v
  let r := y.set lane.temp (x.regs 0)
  have send := atPC.link.halt (s := ⟨offset,x⟩) a.view (step_halt pos) (W q K)
  let l := r.set 64 (r.regs 51)
  have last : Next (W q K) Q ⟨port pc A,r⟩ ⟨site pc A,l⟩ :=
    step_op (s := ⟨port pc A,r⟩) atPC.input (Op.eval_copy ..)
  have same (i : Fin 64) : l.regs (Fin.castAdd 232 i) = x.regs i := by
    have n1 : Fin.castAdd 232 i ≠ 64 := lane.base_ne i |>.symm
    have n2 : Fin.castAdd 232 i ≠ lane.temp := (lane.temp_ne i).symm
    simp only [l,r,Data.set_regs,Function.update_of_ne n1,Function.update_of_ne n2]
    exact a.regs i
  refine ⟨l,.tail _ _ _ _ send last,?_,?_,a.mem,same⟩
  · have e : l.regs 64 = l.regs 51 := by simp [l]
    exact e.trans ((same 51).trans eq)
  · intro i
    exact (same (Fin.castAdd 16 i)).trans ((left 48 f).get _ _)

theorem Placed.returning (atPC : Placed Q pc A offset G)
    (r : TicketPatch.Replied q K T C v y u (H.disjoint X b).val E)
    (same : ∀ j : Fin 64, y.regs (Fin.castAdd 232 j) = (data (left 48 f) v).regs j) :
    ∃ l, Runs (W q K) Q ⟨back pc A G,u⟩ ⟨loc (pc+1) (offset+1),l⟩ 2 ∧
      Aligned q K E (result q T C (LinkTrial.bit (H.disjoint X b).val) (data (left 48 f) v)) l := by
  let l := u.set 64 0
  have first : Next (W q K) Q ⟨back pc A G,u⟩ ⟨back pc A G+1,l⟩ :=
    step_op (s := ⟨back pc A G,u⟩) atPC.clear (Data.put_of_fits (fits_zero _))
  refine ⟨l,.head _ _ _ _ first (.single (step_jump atPC.resume)),?_,by simp [l],r.mem⟩
  intro i
  have ne : Fin.castAdd 232 i ≠ 64 := (lane.base_ne i).symm
  simp only [l,result,Data.set_regs,Function.update_of_ne ne]
  by_cases e : i = 31
  · rw [e,Function.update_self]
    exact r.reply.bit
  have hi : Fin.castAdd 232 i ≠ 31 := fun g => e (Fin.ext (congrArg (fun j : Fin R => j.val) g))
  rw [Function.update_of_ne e,r.saved _ i.isLt hi,same]

theorem Placed.restore (atPC : Placed Q pc A offset G)
    (pos : (A.code 0)[offset]? = some (.halt 0)) (req : LinkTrial.Service q key H X b T B C v)
    (lim : (H.card X).val+b ≤ K) (eq : f 3 = K)
    (a : Aligned q K D (data (left 48 f) v) y) (hd : Words (localWidth q K) D) :
    ∃ u E m, Journey key q K Q G ⟨loc (pc+1) offset,y⟩ ⟨loc (pc+1) (offset+1),u⟩ m ∧
      Aligned q K E (data (left 48 f) (LinkTrial.reply q T C (H.disjoint X b).val v)) u ∧
      Words (localWidth q K) E ∧ m ≤ 32*TicketMachine.charge H X b := by
  obtain ⟨l,first,k,p,mem,same⟩ := atPC.submit pos a eq
  obtain ⟨x,E,n,call,answer,words,le⟩ :=
    (TicketPatch.uniform req lim k p mem hd atPC.atCall).trace
  obtain ⟨u,last,done⟩ := atPC.returning answer same
  rw [reply_eq]
  refine ⟨u,E,_,.seq (.seq (.code first) (.call lim call)) (.code last),done,words,?_⟩
  have bound := TicketPatch.time H X b
  have pos : 1 ≤ TicketMachine.charge H X b := by simp only [TicketMachine.charge]; omega
  omega

theorem lift (atPC : Placed Q pc A offset G) (tr : Back.Trace key q (A.code 0) offset K s z n)
    (ha : A.Good) (hs : s.data.Bounded (width q+1)) (a : Aligned q K D s.data y)
    (hd : Words (localWidth q K) D) :
    ∃ u E m, Journey key q K Q G ⟨loc (pc+1) s.pc,y⟩ ⟨loc (pc+1) z.pc,u⟩ m ∧
      Aligned q K E z.data u ∧ Words (localWidth q K) E ∧
      z.data.Bounded (width q+1) ∧ m ≤ 32*n := by
  induction tr generalizing D y with
  | code go =>
    obtain ⟨u,steps,done⟩ := atPC.code ha a hs go
    exact ⟨u,D,_,.code steps,done,hd,go.bounded hs,by omega⟩
  | ticket pos req lim f eq =>
    obtain ⟨u,E,m,go,done,words,le⟩ := atPC.restore pos req lim eq a hd
    refine ⟨u,E,m,go,done,words,?_,le⟩
    simp only [reply_eq]
    exact result_bound req hs
  | seq _ _ l r =>
    obtain ⟨v,F,n1,go,aligned,words,bound,le⟩ := l hs a hd
    obtain ⟨u,E,n2,last,done,fit,ok,lt⟩ := r bound aligned words
    exact ⟨u,E,_,go.seq last,done,fit,ok,by omega⟩

theorem execute {s z : Data 64}
    (tr : Back.Trace key q (A.code 0) offset K ⟨0,s⟩ ⟨A.size,z⟩ n)
    (ha : A.Good) (hs : s.Bounded (width q+1))
    (pr : ∀ i : Fin 64, y.regs (Fin.castAdd 232 i) = s.regs i)
    (mem : y.mem = pair (localWidth q K+1) s.mem D) (hd : Words (localWidth q K) D)
    (here : At Q pc ((block A offset G).code pc)) :
    ∃ u E m, Journey key q K Q G ⟨pc,y⟩ ⟨pc+(block A offset G).size,u⟩ m ∧
      (∀ i : Fin 64, u.regs (Fin.castAdd 232 i) = z.regs i) ∧
      u.mem = pair (localWidth q K+1) z.mem E ∧ Words (localWidth q K) E ∧ m ≤ 32*n+2 := by
  let a := y.set 64 0
  have atPC := placed here
  have first : Next (W q K) Q ⟨pc,y⟩ ⟨loc (pc+1) 0,a⟩ :=
    step_op (s := ⟨pc,y⟩) atPC.init (Data.put_of_fits (fits_zero _))
  have aligned : Aligned q K D s a := by
    refine ⟨?_,by simp [a],mem⟩
    intro i
    have ne : Fin.castAdd 232 i ≠ 64 := (lane.base_ne i).symm
    simp only [a,Data.set_regs,Function.update_of_ne ne,pr]
  obtain ⟨u,E,m,go,done,words,_,le⟩ := lift atPC tr ha hs aligned hd
  have last : Next (W q K) Q ⟨loc (pc+1) A.size,u⟩ ⟨pc+(block A offset G).size,u⟩ := by
    have he : pc+(block A offset G).size = back pc A G + 2 := by
      change pc+(1+(2*A.size+(2+((TicketPatch.block G).size+2)))) = _
      unfold back site port
      omega
    rw [he]
    exact step_jump atPC.finish
  exact ⟨u,E,_,.seq (.seq (.code (.single first)) go) (.code (.single last)),
    done.regs,done.mem,words,by omega⟩

end DFVS.Flat.TicketBack
