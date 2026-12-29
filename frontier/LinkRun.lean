import LinkStep

/-!
# Runs of linked workers

The two-instruction simulation composes in any larger program with
the required code fragment. The terminal theorem also records the
worker's final data. No assumptions are made about the next instruction
at the caller's continuation address.
-/
namespace DFVS.Flat.Link
open Cslib.WordRAM

variable {r R w W off start ret pc n v : ℕ} {L : Layout r R}
  {P : Program .standard r} {Q : Program .standard R}
  {s t : State r} {y z : Data R}

theorem Linked.runs (link : Linked L start ret P Q)
    (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : View L w off s.data y)
    (go : Runs w P s t n) :
    ∃ z, Runs W Q ⟨loc start s.pc,y⟩ ⟨loc start t.pc,z⟩ (2*n) ∧
      View L w off t.data z ∧ Frame L w off y z := by
  induction go with
  | refl => exact ⟨y,.refl _,hy,Frame.refl ..⟩
  | tail _ _ _ prefixGo stepGo ih =>
    obtain ⟨m,steps,view,fr⟩ := ih
    obtain ⟨z,run,last,h⟩ := link.next room hp (Runs.bounded prefixGo hx) view stepGo
    rw [Nat.mul_succ]
    exact ⟨z,steps.trans run,last,fr.trans h⟩

theorem Linked.terminal (link : Linked L start ret P Q)
    (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : View L w off s.data y)
    (go : Runs w P s t n) (stop : step w P t = .halt v) :
    ∃ z, Runs W Q ⟨loc start s.pc,y⟩ ⟨ret,z⟩ (2*(n+1)) ∧
      z.regs L.temp = v ∧ View L w off t.data z ∧ Frame L w off y z := by
  obtain ⟨m,steps,view,fr⟩ := link.runs room hp hx hy go
  rw [Nat.mul_succ]
  exact ⟨m.set L.temp v,steps.trans (link.halt view stop W),
    Function.update_self ..,view.temp v,fr.trans (Frame.temp ..)⟩

theorem Linked.executes (link : Linked L start ret P Q)
    (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : View L w off s.data y)
    (go : Executes w P s v n) :
    ∃ z, Runs W Q ⟨loc start s.pc,y⟩ ⟨ret,z⟩ (2*n) ∧ z.regs L.temp = v ∧
      Frame L w off y z ∧
      ∃ t, Runs w P s t (n-1) ∧ step w P t = .halt v ∧ View L w off t.data z := by
  obtain ⟨t,m,r,stop,rfl⟩ := go
  obtain ⟨z,steps,answer,view,fr⟩ := link.terminal room hp hx hy r stop
  exact ⟨z,steps,answer,fr,t,r,stop,view⟩

/-- The fragment can be placed immediately before a single ordinary
halt to run the worker as an independent wider machine. -/
def wrapper (L : Layout r R) (P : Program .standard r) : Program .standard R :=
  compile L 0 (2*P.length) P ++ [.halt L.temp]

theorem wrapper_fixed (L : Layout r R) (hp : P.IsRandFree) (hw : ¬P.ReadsWidth) :
    (wrapper L P).length = 2*P.length+1 ∧ (wrapper L P).IsRandFree ∧
      ¬(wrapper L P).ReadsWidth := by
  refine ⟨by simp [wrapper,length],?_,?_⟩
  · intro i hi
    rw [wrapper,List.mem_append,List.mem_singleton] at hi
    rcases hi with h|rfl
    · exact randFree L _ _ hp _ h
    trivial
  rintro ⟨i,hi,h⟩
  rw [wrapper,List.mem_append,List.mem_singleton] at hi
  rcases hi with hx|rfl
  · exact noWidth L 0 (2*P.length) hw ⟨_,hx,h⟩
  exact h

theorem wrapper_executes (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : View L w off s.data y)
    (go : Executes w P s v n) :
    Executes W (wrapper L P) ⟨loc 0 s.pc,y⟩ v (2*n+1) := by
  have link : Linked L 0 (2*P.length) P (wrapper L P) :=
    Linked.append L P [] [.halt L.temp] (2*P.length)
  obtain ⟨z,steps,answer,_⟩ := link.executes room hp hx hy go
  have fetch : (wrapper L P)[2*P.length]? = some (.halt L.temp) := by
    rw [wrapper,List.getElem?_append_right (by rw [length]),length,Nat.sub_self]
    rfl
  have stop := step_halt (w := W) (s := ⟨2*P.length,z⟩) fetch
  rw [show (State.mk (2*P.length) z).data.regs L.temp = v from answer] at stop
  exact Executes.of_runs steps (Executes.halt stop)

/-- Source memory beyond the word range never changes. This is useful
when a caller represents the worker by a total memory function. -/
theorem source_outside (hx : s.data.Bounded w) (go : Runs w P s t n)
    {a : ℕ} (ha : 2^w ≤ a) : t.data.mem a = s.data.mem a := by
  induction go with
  | refl => rfl
  | tail t u _ h stepGo ih =>
    apply Eq.trans _ ih
    have hb := Runs.bounded h hx
    unfold Next at stepGo
    cases hpc : P[t.pc]? with
    | none => simp [step,hpc] at stepGo
    | some ins =>
      cases ins with
      | op o =>
        cases he : o.eval w t.data with
        | none => rw [step_op_fault hpc he] at stepGo; cases stepGo
        | some x =>
          rw [step_op hpc he] at stepGo
          cases stepGo
          change x.mem a = _
          cases o with
          | const d v =>
            obtain ⟨_,rfl⟩ := Data.put_eq_some.mp he
            rfl
          | alu f d args =>
            obtain ⟨_,_,_,rfl⟩ := Op.eval_alu_eq_some.mp he
            rfl
          | load | copy => cases he; rfl
          | store d j =>
            cases he
            exact Function.update_of_ne (ne_of_gt (lt_of_lt_of_le (hb.1 d) ha)) _ _
      | jump j => rw [step_jump hpc] at stepGo; cases stepGo; rfl
      | branch c j => rw [step_branch hpc] at stepGo; cases stepGo; rfl
      | halt j => rw [step_halt hpc] at stepGo; cases stepGo
      | rand d a => rw [step_rand hpc] at stepGo; cases stepGo

theorem Frame.full (fr : Frame L w off y z) (hx : s.data.Bounded w)
    (go : Runs w P s t n) (init : ∀ a, y.mem (off+a) = s.data.mem a)
    (view : View L w off t.data z) (a : ℕ) : z.mem (off+a) = t.data.mem a := by
  by_cases ha : Fits w a
  · exact view.mem _ ha
  have hi : 2^w ≤ a := Nat.le_of_not_gt ha
  rw [fr.mem _ (.inr (Nat.add_le_add_left hi off)),init,source_outside hx go hi]

/-- One canonical register configuration. The caller supplies the
memory containing the worker array and keeps its other registers. -/
def initial (_h : r+2 ≤ R) (off : ℕ) (x : Data r) (y : Data R) : Data R :=
  ⟨fun i => if hi : i.val < r then x.regs ⟨i.val,hi⟩ else
      if i.val = r then off else y.regs i,y.mem⟩

theorem initial_view (h : r+2 ≤ R) {x : Data r}
    (mem : ∀ a, Fits w a → y.mem (off+a) = x.mem a) :
    View (Layout.low h) w off x (initial h off x y) := by
  refine ⟨?_,?_,mem⟩
  · intro i
    simp [initial,Layout.low,i.isLt]
  simp [initial,Layout.low]

theorem initial_bounded (h : r+2 ≤ R) (room : off+2^w ≤ 2^W) {x : Data r}
    (hx : x.Bounded w) (hy : y.Bounded W) : (initial h off x y).Bounded W := by
  refine ⟨?_,hy.2⟩
  intro i
  change Fits W (if hi : i.val < r then x.regs ⟨i.val,hi⟩ else
      if i.val = r then off else y.regs i)
  split
  · exact (hx.1 _).mono (widen room)
  split
  · exact address room (fits_zero w)
  exact hy.1 i


private theorem deterministic {u : State r} (a : Runs w P s t n) (b : Runs w P s u n) :
    t = u := by
  induction a generalizing u with
  | refl => exact b.zero
  | tail i _ _ _ h ih =>
    obtain ⟨j,p,q⟩ := b.succ
    obtain rfl := ih p
    exact Outcome.next.inj (h.symm.trans q)

private theorem source_prefix (go : Runs w P s t n) {k : ℕ} (hk : k ≤ n)
    (stop : ∃ i, P[t.pc]? = some i) :
    ∃ u, Runs w P s u k ∧ ∃ i, P[u.pc]? = some i := by
  induction go with
  | refl =>
    have : k = 0 := by omega
    subst k
    exact ⟨s,.refl _,stop⟩
  | tail u t m r stepGo ih =>
    by_cases eq : k = m+1
    · subst k; exact ⟨t,.tail _ _ _ _ r stepGo,stop⟩
    apply ih (by omega)
    cases hpc : P[u.pc]? with
    | none => simp [Next,step,hpc] at stepGo
    | some i => exact ⟨i,rfl⟩

private theorem first_frame {pc : ℕ} {i : Instr .standard r} {u : State R}
    (fetch : Q[pc]? = some (.op (first L i)))
    (go : Next W Q ⟨pc,y⟩ u) : Frame L w off y u.data := by
  unfold Next at go
  cases he : (first L i).eval W y with
  | none =>
    rw [step_op_fault (s := ⟨pc,y⟩) fetch he] at go
    cases go
  | some m =>
    rw [step_op (s := ⟨pc,y⟩) fetch he] at go
    cases go
    change Frame L w off y m
    cases i with
    | op o =>
      cases o with
      | load | store =>
        simp only [first,prepare,Op.eval_bin] at he
        obtain ⟨_,rfl⟩ := Data.put_eq_some.mp he
        exact Frame.temp ..
      | _ => cases he; exact Frame.temp ..
    | _ => cases he; exact Frame.temp ..

/-- The protected region and caller registers survive every intermediate
instruction, even at an odd step count between the two instructions of
one compiled pair. -/
theorem Linked.safe (link : Linked L start ret P Q)
    (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : View L w off s.data y)
    (go : Executes w P s v n) {u : State R} {k : ℕ}
    (hk : k ≤ 2*n) (part : Runs W Q ⟨loc start s.pc,y⟩ u k) :
    Frame L w off y u.data := by
  by_cases endCall : k = 2*n
  · subst k
    obtain ⟨z,steps,_,fr,_⟩ := link.executes room hp hx hy go
    rw [deterministic part steps]
    exact fr
  obtain ⟨t,m,r,stop,rfl⟩ := go
  have valid : ∃ i, P[t.pc]? = some i := by
    cases hpc : P[t.pc]? with
    | none => simp [step,hpc] at stop
    | some i => exact ⟨i,rfl⟩
  obtain ⟨a,source,i,hpc⟩ := source_prefix r (k := k/2) (by omega) valid
  obtain ⟨z,steps,_,fr⟩ := link.runs room hp hx hy source
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with h|h
  · rw [h] at part
    rw [deterministic part steps]
    exact fr
  rw [h] at part
  obtain ⟨b,before,last⟩ := part.succ
  rw [deterministic before steps] at last
  exact fr.trans (first_frame (link hpc).1 last)

end DFVS.Flat.Link
