import Induce

/-!
# Lifting both child answers and building the restoration mask

The key space is inherited from the root. In order, eight banks of
capacity R are A, B, S, x, y, the two promoted answers, and W. Only
entries at live keys are meaningful. In particular the child answer
banks need no clearing before a call. Both child success flags are
tested before the first memory access.
-/
namespace DFVS.Flat.Merge
open Cslib.WordRAM
open Induce (Mem)

/-- Registers 0 and 1 are constants, 2 and 3 are child success bits,
4 and 5 hold the cursor and stop, 6 through 10 are temporaries,
and 11 through 17 hold the seven nonzero bank offsets. -/
def program : Program .standard 18 := [
  .branch (.eq 2 0) 27, .branch (.eq 3 0) 27,
  .branch (.eq 4 5) 26, .op (.load 6 4),
  .op (.bin .add 4 4 1), .op (.bin .add 4 4 1),
  -- 6. Look up x only on A, y only on B.
  .op (.load 8 6), .branch (.eq 8 0) 10,
  .op (.bin .add 8 6 13), .op (.load 8 8),
  .op (.bin .add 9 6 11), .op (.load 9 9), .branch (.eq 9 0) 15,
  .op (.bin .add 9 6 14), .op (.load 9 9),
  -- 15. Read S, store the lifts, take their union with S, and store W.
  .op (.bin .add 10 6 12), .op (.load 10 10),
  .op (.bin .add 7 6 15), .op (.store 7 8),
  .op (.bin .add 7 6 16), .op (.store 7 9),
  .op (.bin .or 10 10 8), .op (.bin .or 10 10 9),
  .op (.bin .add 7 6 17), .op (.store 7 10), .jump 2,
  .halt 1, .halt 0]

theorem fixed : program.length = 28 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  R : ℕ
  left : ℕ
  right : ℕ
  i : ℕ
  e : ℕ
  u : ℕ
  ptr : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def Bank.data (z : Bank) : Data 18 :=
  ⟨![0,1,z.left,z.right,z.i,z.e,z.u,z.ptr,z.a,z.b,z.c,
      z.R,2*z.R,3*z.R,4*z.R,5*z.R,6*z.R,7*z.R],z.mem⟩

private def Bank.put (z : Bank) (r : Fin 18) (v : ℕ) :=
  match r.val with
  | 4 => {z with i := v}
  | 6 => {z with u := v}
  | 7 => {z with ptr := v}
  | 8 => {z with a := v}
  | 9 => {z with b := v}
  | 10 => {z with c := v}
  | _ => z

private theorem Bank.set (z : Bank) (r : Fin 18) (v : ℕ)
    (hr : 4 ≤ r.val ∧ r.val ≠ 5 ∧ r.val ≤ 10) :
    z.data.set r v = (z.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (x : Bank) (q : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨q,y.data⟩ steps

variable {w pc q t : ℕ} {x y : Bank}

private theorem test (c : Cond 18) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : c.Holds x.data) (r : Run w j x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_pos hc]

private theorem skip (c : Cond 18) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds x.data) (r : Run w (pc+1) x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_neg hc]

private theorem load (a b : Fin 18) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : 4 ≤ a.val ∧ a.val ≠ 5 ∧ a.val ≤ 10) (hv : x.mem (x.data.regs b) = v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem calcWord (op : BinOp) (a b c : Fin 18) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op a b c)))
    (ha : 4 ≤ a.val ∧ a.val ≠ 5 ∧ a.val ≤ 10)
    (hv : op.eval (x.data.regs b) (x.data.regs c) = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem save (a : Fin 18) (i v : ℕ) (hp : program[pc]? = some (.op (.store 7 a)))
    (hi : x.ptr = i) (hv : x.data.regs a = v)
    (r : Run w (pc+1) {x with mem := Function.update x.mem i v} q y t) :
    Run w pc x q y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

variable {M N : Mem} {R i e u a b c j : ℕ}

/-- A missing child vertex imposes no condition on its answer word. -/
structure Lookup (M : Mem) (flag addr : ℕ) (s : Bool) : Prop where
  zero : M flag = 0 → s = false
  hit : M flag ≠ 0 → M addr = s.toNat

private theorem left (hu : u < R) (hw : Fits w (8*R))
    {s : Bool} (hs : Lookup M u (u+3*R) s) :
    ∃ l ≤ 4, Run w 6 ⟨M,R,1,1,i,e,u,j,a,b,c⟩ 10 ⟨M,R,1,1,i,e,u,j,s.toNat,b,c⟩ l := by
  by_cases hz : M u = 0
  · rw [hs.zero hz]
    refine ⟨2,by decide,?_⟩
    refine load 8 6 0 rfl (by decide) hz ?_
    exact test (.eq 8 0) 10 rfl rfl (.refl _)
  refine ⟨4,le_rfl,?_⟩
  refine load 8 6 (M u) rfl (by decide) rfl ?_
  refine skip (.eq 8 0) 10 rfl hz ?_
  refine calcWord .add 8 6 13 (u+3*R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  exact load 8 8 s.toNat rfl (by decide) (hs.hit hz) (.refl _)

private theorem right (hu : u < R) (hw : Fits w (8*R))
    {s : Bool} (hs : Lookup M (u+R) (u+4*R) s) :
    ∃ l ≤ 5, Run w 10 ⟨M,R,1,1,i,e,u,j,a,b,c⟩ 15 ⟨M,R,1,1,i,e,u,j,a,s.toNat,c⟩ l := by
  by_cases hz : M (u+R) = 0
  · rw [hs.zero hz]
    refine ⟨3,by decide,?_⟩
    refine calcWord .add 9 6 11 (u+R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine load 9 9 0 rfl (by decide) hz ?_
    exact test (.eq 9 0) 15 rfl rfl (.refl _)
  refine ⟨5,le_rfl,?_⟩
  refine calcWord .add 9 6 11 (u+R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 9 9 (M (u+R)) rfl (by decide) rfl ?_
  refine skip (.eq 9 0) 15 rfl hz ?_
  refine calcWord .add 9 6 14 (u+4*R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  exact load 9 9 s.toNat rfl (by decide) (hs.hit hz) (.refl _)

private theorem union (a b : Bool) :
    BinOp.or.eval a.toNat b.toNat = (a || b).toNat := by cases a <;> cases b <;> rfl

private theorem bit (h : Fits w 1) (b : Bool) : Fits w b.toNat :=
  h.of_le (by cases b <;> decide)

def write (M : Mem) (R u : ℕ) (s l r : Bool) :=
  Function.update (Function.update (Function.update M (u+5*R) l.toNat) (u+6*R) r.toNat)
    (u+7*R) ((s || l) || r).toNat

private theorem store (hu : u < R) (hw : Fits w (8*R)) {s l r : Bool}
    (hs : M (u+2*R) = s.toNat) :
    Run w 15 ⟨M,R,1,1,i,e,u,j,l.toNat,r.toNat,c⟩ 2
      ⟨write M R u s l r,R,1,1,i,e,u,u+7*R,l.toNat,r.toNat,((s || l) || r).toNat⟩ 11 := by
  have ho : Fits w 1 := hw.of_le (by omega)
  refine calcWord .add 10 6 12 (u+2*R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 10 10 s.toNat rfl (by decide) hs ?_
  refine calcWord .add 7 6 15 (u+5*R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine save 8 (u+5*R) l.toNat rfl rfl rfl ?_
  refine calcWord .add 7 6 16 (u+6*R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine save 9 (u+6*R) r.toNat rfl rfl rfl ?_
  refine calcWord .or 10 10 8 _ rfl (by decide) (union s l) (bit ho _) ?_
  refine calcWord .or 10 10 9 _ rfl (by decide) (union (s || l) r) (bit ho _) ?_
  refine calcWord .add 7 6 17 (u+7*R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine save 10 (u+7*R) ((s || l) || r).toNat rfl rfl rfl ?_
  exact .single (step_jump (t := 2) rfl)

private theorem record (hi : i+2 ≤ e) (he : Fits w e) (hR : 8*R ≤ i)
    {v : ℕ} (hv : v < R) (hm : M i = v) {s l r : Bool}
    (hl : Lookup M v (v+3*R) l) (hr : Lookup M (v+R) (v+4*R) r)
    (hs : M (v+2*R) = s.toNat) :
    ∃ z ≤ 24, Run w 2 ⟨M,R,1,1,i,e,u,j,a,b,c⟩ 2
      ⟨write M R v s l r,R,1,1,i+2,e,v,v+7*R,l.toNat,r.toNat,((s || l) || r).toNat⟩ z := by
  have hw := he.of_le (show 8*R ≤ e by omega)
  obtain ⟨t,ht,H⟩ := left (i := i+2) (e := e) (j := j) (a := a) (b := b) (c := c) hv hw hl
  obtain ⟨t',ht',H'⟩ := right (i := i+2) (e := e) (j := j) (a := l.toNat) (b := b) (c := c)
    hv hw hr
  refine ⟨t+t'+11+4,by omega,?_⟩
  refine skip (.eq 4 5) 26 rfl (show i ≠ e by omega) ?_
  refine load 6 4 v rfl (by decide) hm ?_
  refine calcWord .add 4 4 1 (i+1) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine calcWord .add 4 4 1 (i+2) rfl (by decide) rfl (he.of_le hi) ?_
  exact (H.trans H').trans (store hv hw hs)

variable {V : Type} {key : V → ℕ} {S L D : Indexed.Mask V}

private def Cell (R u z : ℕ) :=
  z = u+5*R ∨ z = u+6*R ∨ z = u+7*R

private theorem write_away {s l r : Bool} {z : ℕ} (hz : ¬Cell R u z) :
    write M R u s l r z = M z := by
  unfold Cell at hz
  rw [write,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

private def At (N : Mem) (R u : ℕ) (s l r : Bool) :=
  N (u+5*R) = l.toNat ∧ N (u+6*R) = r.toNat ∧ N (u+7*R) = ((s || l) || r).toNat

private theorem write_at (hu : u < R) (s l r : Bool) :
    At (write M R u s l r) R u s l r := by
  have h₁ : u+5*R ≠ u+7*R := by omega
  have h₂ : u+5*R ≠ u+6*R := by omega
  have h₃ : u+6*R ≠ u+7*R := by omega
  simp [At,write,Function.update_of_ne h₁,Function.update_of_ne h₂,Function.update_of_ne h₃]

private structure Ready (M : Mem) (R : ℕ) (key : V → ℕ) (S L D : Indexed.Mask V) : Prop where
  l : ∀ v, Lookup M (key v) (key v+3*R) (L v)
  r : ∀ v, Lookup M (key v+R) (key v+4*R) (D v)
  s : ∀ v, M (key v+2*R) = (S v).toNat

private theorem Ready.frame (h : Ready M R key S L D) (hk : ∀ v, key v < R)
    (he : ∀ z, z < 5*R → N z = M z) : Ready N R key S L D := by
  constructor
  · intro v
    have := hk v
    exact ⟨by rw [he _ (by omega)]; exact (h.l v).zero,
       by rw [he _ (by omega),he _ (by omega)]; exact (h.l v).hit⟩
  · intro v
    have := hk v
    exact ⟨by rw [he _ (by omega)]; exact (h.r v).zero,
      by rw [he _ (by omega),he _ (by omega)]; exact (h.r v).hit⟩
  · intro v
    have := hk v
    exact (he _ (by omega)).trans (h.s v)

private structure Written (M N : Mem) (R : ℕ) (key : V → ℕ)
    (S L D : Indexed.Mask V) (vs : List V) : Prop where
  values : ∀ v ∈ vs, At N R (key v) (S v) (L v) (D v)
  frame : ∀ z, (∀ v ∈ vs, ¬Cell R (key v) z) → N z = M z

private theorem Written.cons (hk : ∀ v, key v < R) (hinj : Function.Injective key)
    (v : V) {vs : List V} (hv : v ∉ vs)
    (ht : Written (write M R (key v) (S v) (L v) (D v)) N R key S L D vs) :
    Written M N R key S L D (v::vs) := by
  constructor
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · have keep (j : ℕ) (hc : Cell R (key z) j) :
          N j = write M R (key z) (S z) (L z) (D z) j := by
        apply ht.frame
        intro u hu
        have hn : key u ≠ key z := fun he => hv ((hinj he) ▸ hu)
        have := hk u
        have := hk z
        unfold Cell at *
        omega
      unfold At
      rw [keep _ (.inl rfl),keep _ (.inr (.inl rfl)),keep _ (.inr (.inr rfl))]
      exact write_at (hk z) _ _ _
    · exact ht.values _ h
  · intro z hz
    rw [ht.frame _ (fun a ha => hz a (List.mem_cons_of_mem _ ha))]
    exact write_away (hz v (by simp))

private theorem scan (vs : List V) (hvs : vs.Nodup)
    (hk : ∀ v, key v < R) (hinj : Function.Injective key) (hR : 8*R ≤ i)
    (he : i+2*vs.length = e) (hw : Fits w e) (hm : Ready M R key S L D)
    (hr : Block.HoldsList i (Induce.words key (Induce.diag vs)) M) :
    ∃ N x y l r s z, z ≤ 24*vs.length ∧ Written M N R key S L D vs ∧
      Run w 2 ⟨M,R,1,1,i,e,u,j,a,b,c⟩ 2 ⟨N,R,1,1,e,e,x,y,l,r,s⟩ z := by
  induction vs generalizing M i u j a b c with
  | nil =>
    have : i = e := by simpa using he
    subst i
    exact ⟨M,u,j,a,b,c,0,le_rfl,⟨by simp,fun _ _ => rfl⟩,.refl _⟩
  | cons v vs ih =>
    rw [List.length_cons,Nat.mul_succ] at he
    obtain ⟨hv,hvs⟩ := List.nodup_cons.mp hvs
    obtain ⟨hi,_,hr⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    obtain ⟨t,ht,step⟩ := record (u := u) (j := j) (a := a) (b := b) (c := c)
      (by omega) hw hR (hk v) hi (hm.l v) (hm.r v) (hm.s v)
    let P := write M R (key v) (S v) (L v) (D v)
    have frame (z : ℕ) (hz : z < 5*R ∨ 8*R ≤ z) : P z = M z := by
      have := hk v
      exact write_away (by unfold Cell; omega)
    obtain ⟨N,x,y,l,r,s,z,hz,hN,tail⟩ := ih (i := i+2) (u := key v) (j := key v+7*R)
      (a := (L v).toNat) (b := (D v).toNat) (c := ((S v || L v) || D v).toNat)
      hvs (by omega) (by omega) (hm.frame hk (fun z hz => frame z (.inl hz)))
      (hr.frame fun z hz _ => frame z (.inr (by omega)))
    exact ⟨N,x,y,l,r,s,t+z,by rw [List.length_cons]; omega,
      Written.cons hk hinj v hv hN,step.trans tail⟩

def entry (M : Mem) (d : Indexed.Data V) (R i : ℕ) (l r : Bool) : Bank :=
  ⟨M,R,l.toNat,r.toNat,i,i+2*d.vs.length,0,0,0,0,0⟩

/-- The failure branches return before any memory access. -/
theorem rejected (d : Indexed.Data V) (M : Mem) (w R i : ℕ)
    (l r : Bool) (hf : l = false ∨ r = false) :
    let z := entry M d R i l r
    ∃ s, Run w 0 z 27 z s ∧ s+1 ≤ 3 ∧
      run w program 3 ⟨0,z.data⟩ = some (0,s+1) := by
  let z := entry M d R i l r
  have early : ∃ s, Run w 0 z 27 z s ∧ s+1 ≤ 3 := by
    cases l with
    | false => exact ⟨1,test (.eq 2 0) 27 rfl rfl (.refl _),by decide⟩
    | true =>
      have h : r = false := hf.resolve_left (by decide)
      subst r
      refine ⟨2,?_,le_rfl⟩
      refine skip (.eq 2 0) 27 rfl (by decide : (1:ℕ) ≠ 0) ?_
      exact test (.eq 3 0) 27 rfl rfl (.refl _)
  obtain ⟨s,hr,hs⟩ := early
  have hx : step w program ⟨27,z.data⟩ = .halt 0 := step_halt (i := 0) (s := ⟨27,z.data⟩) rfl
  exact ⟨s,hr,hs,run_mono (Executes.of_runs hr (Executes.halt hx)).run_eq hs⟩

variable [Fintype V] [DecidableEq V]

def W (d : Indexed.Data V) (p : Indexed.Division V)
    (l : Indexed.Mask ↥(Indexed.read p.A)) (r : Indexed.Mask ↥(Indexed.read p.B)) :=
  (d.materialize (Indexed.cup (Indexed.cup p.S (d.promote p.A l).val)
    (d.promote p.B r).val)).val

def charge (d : Indexed.Data V)
    (f : Indexed.Data V → Indexed.Mask V → ℕ → Indexed.Code (Option (Indexed.Mask V)))
    (k : ℕ) (p : Indexed.Division V)
    (l : Option (Indexed.Mask ↥(Indexed.read p.A)))
    (r : Option (Indexed.Mask ↥(Indexed.read p.B))) : ℕ :=
  match l,r with
  | some x,some y => 24*d.vs.length+4+(d.restore f (W d p x y) k).time
  | _,_ => 3

theorem join_eq (d : Indexed.Data V)
    (f : Indexed.Data V → Indexed.Mask V → ℕ → Indexed.Code (Option (Indexed.Mask V)))
    (k : ℕ) (p : Indexed.Division V)
    (l : Indexed.Mask ↥(Indexed.read p.A)) (r : Indexed.Mask ↥(Indexed.read p.B)) :
    (d.join f k p (some l) (some r)).val = (d.restore f (W d p l r) k).val ∧
    (d.join f k p (some l) (some r)).time =
      6*d.vs.length+6+(d.restore f (W d p l r) k).time := by
  simp only [Indexed.Data.join,Indexed.Code.val_bind,Indexed.Code.time_bind,W,
    Indexed.Data.promote,Indexed.Data.time_materialize]
  exact ⟨trivial,by omega⟩

theorem charge_le (d : Indexed.Data V)
    (f : Indexed.Data V → Indexed.Mask V → ℕ → Indexed.Code (Option (Indexed.Mask V)))
    (k : ℕ) (p : Indexed.Division V)
    (l : Option (Indexed.Mask ↥(Indexed.read p.A)))
    (r : Option (Indexed.Mask ↥(Indexed.read p.B))) :
    charge d f k p l r ≤ 4*(d.join f k p l r).time := by
  cases l with
  | none => cases r <;> exact (by decide : 3 ≤ 4*1)
  | some x =>
    cases r with
    | none => exact (by decide : 3 ≤ 4*1)
    | some y =>
      rw [charge,(join_eq d f k p x y).2]
      omega

private theorem lookup {d : Indexed.Data V} (hd : d.Valid) {A : Indexed.Mask V}
    {l : Indexed.Mask ↥(Indexed.read A)} {g h : ℕ}
    (ha : Induce.Marks M key A g i)
    (hl : Induce.Marks M (Induce.childKey key A) l h i) (v : V) :
    Lookup M (key v+g) (key v+h) ((d.promote A l).val v) := by
  rw [Indexed.Data.promote,hd.materialize]
  by_cases hv : A v = true
  · rw [dif_pos hv]
    exact ⟨fun hz => by simp [ha.read,hv] at hz,
      fun _ => hl.read ⟨v,(Indexed.mem_read _ _).mpr hv⟩⟩
  · rw [dif_neg hv]
    exact ⟨fun _ => rfl,fun hz => by simp [ha.read,hv] at hz⟩

/-- The frame leaves inactive cells of all three outputs untouched as well. -/
structure Merged (w : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (p : Indexed.Division V) (l : Indexed.Mask ↥(Indexed.read p.A))
    (r : Indexed.Mask ↥(Indexed.read p.B)) (R i : ℕ) : Prop where
  left : Induce.Marks N key (d.promote p.A l).val (5*R) i
  right : Induce.Marks N key (d.promote p.B r).val (6*R) i
  union : Induce.Marks N key (W d p l r) (7*R) i
  frame : ∀ z, z < 5*R ∨ 8*R ≤ z → N z = M z
  untouched : ∀ z, (∀ v, z ≠ key v+5*R ∧ z ≠ key v+6*R ∧ z ≠ key v+7*R) → N z = M z
  trace : ∃ z s, Run w 0 (entry M d R i true true) 26 z s ∧
    s+1 ≤ 24*d.vs.length+4 ∧ z.mem = N
  halt : ∃ t ≤ 24*d.vs.length+4, run w program (24*d.vs.length+4)
    ⟨0,(entry M d R i true true).data⟩ = some (1,t)

theorem merge {d : Indexed.Data V} {p : Indexed.Division V}
    {l : Indexed.Mask ↥(Indexed.read p.A)} {r : Indexed.Mask ↥(Indexed.read p.B)}
    (hd : d.Valid) (hk : ∀ v, key v < R) (hinj : Function.Injective key)
    (hR : 8*R ≤ i) (hw : Fits w (i+2*d.vs.length))
    (hr : Block.HoldsList i (Induce.pack key d) M)
    (ha : Induce.Marks M key p.A 0 i) (hb : Induce.Marks M key p.B R i)
    (hs : Induce.Marks M key p.S (2*R) i)
    (hl : Induce.Marks M (Induce.childKey key p.A) l (3*R) i)
    (hy : Induce.Marks M (Induce.childKey key p.B) r (4*R) i) :
    ∃ N, Merged w M N key d p l r R i := by
  have hm : Ready M R key p.S (d.promote p.A l).val (d.promote p.B r).val :=
    ⟨lookup hd ha hl,lookup hd hb hy,hs.read⟩
  obtain ⟨N,x,y,a,b,c,s,ht,hN,hgo⟩ := scan (u := 0) (j := 0) (a := 0) (b := 0) (c := 0)
    d.vs hd.verts.nodup hk hinj hR rfl hw hm (Block.holdsList_append_iff.mp hr).1
  let e := i+2*d.vs.length
  let z : Bank := ⟨N,R,1,1,e,e,x,y,a,b,c⟩
  have done : Run w 2 z 26 z 1 := test (.eq 4 5) 26 rfl rfl (.refl _)
  have path : Run w 0 (entry M d R i true true) 26 z (s+3) := by
    refine skip (.eq 2 0) 27 rfl (by decide : (1:ℕ) ≠ 0) ?_
    refine skip (.eq 3 0) 27 rfl (by decide : (1:ℕ) ≠ 0) ?_
    exact hgo.trans done
  have values := fun v => hN.values v (hd.verts.all v)
  refine ⟨N,⟨fun v => by have := hk v; omega, fun v => (values v).1⟩,
    ⟨fun v => by have := hk v; omega, fun v => (values v).2.1⟩,
    ⟨fun v => by have := hk v; omega,?_⟩,?_,?_,⟨z,s+3,path,by omega,rfl⟩,?_⟩
  · rw [W,hd.materialize]
    exact fun v => (values v).2.2
  · intro z hz
    apply hN.frame
    intro v _
    have := hk v
    unfold Cell
    omega
  · intro z hz
    apply hN.frame
    intro v _
    have := hz v
    unfold Cell
    omega
  · have hx : step w program ⟨26,z.data⟩ = .halt 1 :=
      step_halt (i := 1) (s := ⟨26,z.data⟩) rfl
    exact ⟨s+3+1,by omega,run_mono (Executes.of_runs path (Executes.halt hx)).run_eq (by omega)⟩

theorem failure (d : Indexed.Data V)
    (f : Indexed.Data V → Indexed.Mask V → ℕ → Indexed.Code (Option (Indexed.Mask V)))
    (k : ℕ) (p : Indexed.Division V)
    (l : Option (Indexed.Mask ↥(Indexed.read p.A)))
    (r : Option (Indexed.Mask ↥(Indexed.read p.B)))
    (hf : l = none ∨ r = none) :
    (d.join f k p l r).val = none ∧ charge d f k p l r = 3 ∧
      ∃ s, run w program (charge d f k p l r)
        ⟨0,(entry M d R i l.isSome r.isSome).data⟩ = some (0,s) ∧ s ≤ 3 := by
  have he : (d.join f k p l r).val = none ∧ charge d f k p l r = 3 := by
    rcases hf with h|h
    · subst l; cases r <;> exact ⟨rfl,rfl⟩
    · subst r; cases l <;> exact ⟨rfl,rfl⟩
  obtain ⟨s,_,ht,hr⟩ := rejected d M w R i l.isSome r.isSome (by simpa using hf)
  rw [he.2]
  exact ⟨he.1,rfl,s+1,hr,ht⟩

/-- A common width for the parent graph, all eight banks and simultaneous
space for the two child graphs. L is the parent's packed length. -/
def width (R L : ℕ) := Induce.width (4*R) L

theorem room (R L : ℕ) : Fits (width R L) (8*R+L+2*L) := by
  have h := Induce.room (4*R) L
  rw [show 2*(4*R) = 8*R by omega] at h
  exact h

omit [Fintype V] [DecidableEq V] in
theorem bounded {d : Indexed.Data V} {l r : Bool}
    (hm : ∀ z, Fits w (M z)) (hi : 8*R ≤ i)
    (hw : Fits w (i+2*d.vs.length)) (ho : Fits w 1)
    {z : State 18} (hr : Runs w program ⟨0,(entry M d R i l r).data⟩ z t) :
    z.data.Bounded w := by
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro a
  fin_cases a <;> first | exact ho | exact fits_zero w | exact bit ho l | exact bit ho r | exact hw | skip
  all_goals apply hw.of_le
  all_goals simp [entry,Bank.data] <;> omega

end DFVS.Flat.Merge
