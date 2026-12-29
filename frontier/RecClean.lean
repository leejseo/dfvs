import RecLocal

/-! # The certificate for small source addresses is sound -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open TicketPatch (joint)
variable {w q b i j u n c : ℕ} {B D : Mem}
  {x z : Data 48} {s t : State 48} {y v : Data 345}
  {Q : Program .standard 345} {worker : Segment 345}


theorem valid_at {o : Instr .standard 48} {l : Program .standard 48}
    (h : validCode i l = true) (look : l[j]? = some o) : ok (i+j) o = true := by
  induction l generalizing i j with
  | nil => simp at look
  | cons a l ih =>
    rw [validCode,Bool.and_eq_true] at h
    cases j with
    | zero =>
      have : a = o := by simpa using look
      exact this ▸ h.1
    | succ j =>
      rw [List.getElem?_cons_succ] at look
      rw [show i+j.succ = i+1+j by omega]
      exact ih h.2 look

structure Clean (q i : ℕ) (x : Data 48) : Prop where
  regs : ∀ r, small i r = true → Fits (width q) (x.regs r)
  mem : Words (width q) x.mem

theorem Clean.shift (a : Clean q i x) (h : (!guard j || guard i) = true) : Clean q j x := by
  refine ⟨fun r hr => a.regs r ?_,a.mem⟩
  simp only [small,Bool.and_eq_true,Bool.or_eq_true] at h hr ⊢
  exact ⟨hr.1,hr.2.imp_right fun e => h.resolve_left (by simp [e])⟩

theorem Clean.assign {r : Fin 48} (a : Clean q i x) (v : ℕ)
    (h : (r.val == 25 || (!guard (i+1) || guard i)) = true)
    (hv : small (i+1) r = true → Fits (width q) v) :
    Clean q (i+1) (x.set r v) := by
  refine ⟨?_,a.mem⟩
  intro l hl
  by_cases e : l = r
  · subst l; rw [Data.set_regs,Function.update_self]; exact hv hl
  rw [Data.set_regs,Function.update_of_ne e]
  apply a.regs
  simp only [small,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,
    beq_iff_eq] at h hl ⊢
  refine ⟨hl.1,?_⟩
  rcases h with h|h|h
  · left; omega
  · left; simpa [show guard (i+1) = false by simpa using h] using hl.2
  exact Or.inr h

def extend (q b : ℕ) (B D : Mem) (x : Data 48) : Data 48 :=
  ⟨x.regs,joint q (K b) x.mem B D⟩

def expand (q b : ℕ) (B D : Mem) (s : State 48) : State 48 :=
  ⟨s.pc,extend q b B D s.data⟩

theorem low {M : Mem} (h : Fits (width q) i) : joint q (K b) M B D i = M i :=
  (WorkMemory.low (h.mono (show width q ≤ digits q b+1 by
    unfold digits TicketPatch.localWidth; omega))).trans (WorkMemory.low h)

theorem store {M : Mem} (h : Fits (width q) i) (v : ℕ) :
    Function.update (joint q (K b) M B D) i v =
      joint q (K b) (Function.update M i v) B D := by
  funext j
  by_cases e : j = i
  · subst j; rw [Function.update_self,low h,Function.update_self]
  rw [Function.update_of_ne e]
  unfold joint WorkMemory.pair
  split; · split <;> first | rfl | rw [Function.update_of_ne e]
  rfl

theorem operation {o : Op .standard 48} (hx : Clean q i x) (a : ok i (.op o) = true)
    (ho : o.eval (width q) x = some z) :
    Clean q (i+1) z ∧ o.eval (width q) (extend q b B D x) = some (extend q b B D z) := by
  cases o with
  | const r v =>
    obtain ⟨h,rfl⟩ := Data.put_eq_some.mp ho
    exact ⟨hx.assign v a (fun _ => h),Data.put_of_fits h⟩
  | copy r s =>
    cases ho
    simp only [ok,Bool.and_eq_true,Bool.or_eq_true] at a
    exact ⟨hx.assign _ (by simpa only [Bool.or_eq_true] using a.2)
      (fun h => hx.regs s (a.1.resolve_left (by simp [h]))),rfl⟩
  | alu f r args =>
    obtain ⟨v,ev,hv,rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact ⟨hx.assign v a (fun _ => hv),Op.eval_alu_eq_some.mpr ⟨v,ev,hv,rfl⟩⟩
  | load r s =>
    cases ho
    rw [ok,Bool.and_eq_true] at a
    refine ⟨hx.assign _ a.2 (fun _ => hx.mem _),?_⟩
    simp [extend,Op.eval_load,low (hx.regs _ a.1),Data.set]
  | store r s =>
    cases ho
    simp only [ok,Bool.and_eq_true] at a
    refine ⟨⟨(hx.shift a.2).regs,?_⟩,?_⟩
    · intro i
      by_cases e : i = x.regs r
      · rw [e,Data.write_mem,Function.update_self]
        exact hx.regs _ a.1.2
      rw [Data.write_mem,Function.update_of_ne e]
      exact hx.mem _
    simp [extend,Op.eval_store,Data.write,store (hx.regs _ a.1.1)]

theorem next (a : Clean q s.pc s.data) (go : Next (width q) inner s t) :
    Clean q t.pc t.data ∧ Next (width q) inner (expand q b B D s) (expand q b B D t) := by
  unfold Next step at go ⊢
  cases e : inner[s.pc]? with
  | none => simp [e] at go
  | some o =>
    have good : ok s.pc o = true := by simpa only [Nat.zero_add] using valid_at checked e
    cases o with
    | op k =>
      cases hv : k.eval (width q) s.data with
      | none => simp [e,hv] at go
      | some u =>
        simp only [e,hv,Outcome.next.injEq] at go
        subst t
        obtain ⟨c,r⟩ := operation (b := b) (B := B) (D := D) a good hv
        exact ⟨c,by simp only [expand,e,r]⟩
    | jump j =>
      simp only [e,Outcome.next.injEq] at go
      subst t
      exact ⟨a.shift good,by simp only [expand,e]⟩
    | branch c j =>
      simp only [e,Outcome.next.injEq] at go
      subst t
      simp only [ok,Bool.and_eq_true] at good
      have he : c.Holds (extend q b B D s.data) = c.Holds s.data := by cases c <;> rfl
      refine ⟨?_,by simp only [expand,e,he]⟩
      change Clean q (if c.Holds s.data then j else s.pc+1) s.data
      split
      · exact a.shift good.1
      exact a.shift good.2
    | halt _ | rand _ _ => simp [e] at go

theorem tidy (a : Clean q s.pc s.data) (go : Runs (width q) inner s t n) :
    Clean q t.pc t.data ∧ Runs (width q) inner (expand q b B D s) (expand q b B D t) n := by
  induction go with
  | refl => exact ⟨a,.refl _⟩
  | tail u v n _ h ih =>
    obtain ⟨c,r⟩ := ih
    obtain ⟨d,t⟩ := next (b := b) (B := B) (D := D) c h
    exact ⟨d,.tail _ _ _ _ r t⟩

end DFVS.Flat.RecRAM
