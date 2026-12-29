import SccBase

/-!
# First internal arc of the original graph

The SCC routine need only run on the original vertices. Its actual
ranks may differ from the ranks for the walk network. Their equality
tests coincide, so scanning the original arc array in order preserves
even the choice of the first pivot. The scan takes the SCC bank as
input and leaves all memory words unchanged.
-/
namespace DFVS.Flat.PivotScan
open Cslib.WordRAM
open Induce (Mem)
open SccBase (tables rank)
open Indexed (zero Code)
open Cut Net Relation

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {w b q : ℕ} {M : Mem}

section Graph
variable [Fintype V] [DecidableEq V]

private theorem grow (A : V → List V) (x y : V) :
    (∑ z, (Function.update A x (y::A x) z).length) = (∑ z, (A z).length) + 1 := by
  have eq (z : V) : (Function.update A x (y::A x) z).length =
      (A z).length + if x = z then 1 else 0 := by
    by_cases h : z = x
    · simp [h]
    simp [h,Ne.symm h]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
  simp

private theorem build (L : List (V × V)) :
    RamScc.Represents (L.foldl (fun t e => RamScc.emit t e.1 e.2) (RamScc.empty V))
      (fun x y => (x,y) ∈ L) L.length := by
  induction L using List.reverseRecOn with
  | nil => constructor <;> simp [RamScc.empty]
  | append_singleton L e ih =>
    rcases e with ⟨x,y⟩
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton]
    let t := L.foldl (fun t e => RamScc.emit t e.1 e.2) (RamScc.empty V)
    change RamScc.Represents t _ _ at ih
    change RamScc.Represents (RamScc.emit t x y) _ _
    refine ⟨?_,?_,?_,?_⟩
    · intro u v
      by_cases h : u = x
      · subst u
        simp [RamScc.emit,ih.fwd,or_comm]
      simp [RamScc.emit,ih.fwd,h]
    · intro u v
      by_cases h : u = y
      · subst u
        simp [RamScc.emit,ih.rev,or_comm]
      simp [RamScc.emit,ih.rev,h]
    · exact (grow _ _ _).trans_le (Nat.add_le_add_right ih.fwd_len _)
    · exact (grow _ _ _).trans_le (Nat.add_le_add_right ih.rev_len _)

theorem rows (hd : d.Valid) :
    RamScc.Rows d.vs (tables d).fwd (tables d).rev d.rel d.es.length := by
  have h := build d.es
  exact ⟨hd.verts.all,hd.verts.nodup,h.fwd,h.rev,h.fwd_len,h.rev_len⟩

theorem rank_spec (hd : d.Valid) : RamScc.Correct d.rel d.vs.length (rank d) :=
  RamScc.rank_spec hd.verts.length (rows hd)

omit [DecidableEq V] in
theorem walk (d : Indexed.Data V) (u v : V) :
    (d.walkNet zero zero).Can (fun _ => 0) (orig u) (orig v) ↔ ReflTransGen d.rel u v := by
  constructor
  · intro h
    obtain ⟨x,hx,path⟩ := d.walk_orig zero zero h
    cases hx
    clear h
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail e.2.1
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (d.step_arc zero zero ⟨by simp,e,by simp⟩)

theorem tied (hd : d.Valid) (r : (d.walkNet zero zero).Numbering (fun _ => 0)) (u v : V) :
    rank d u = rank d v ↔ r.rank (orig u) = r.rank (orig v) := by
  have h := rank_spec hd
  constructor
  · intro e
    exact le_antisymm (r.anti ((walk d v u).mpr (h.tied e.symm)))
      (r.anti ((walk d u v).mpr (h.tied e)))
  · intro e
    exact le_antisymm (h.anti ((walk d v u).mp (r.tied e.symm)))
      (h.anti ((walk d u v).mp (r.tied e)))

theorem pivot_eq (hd : d.Valid) :
    ((d.es.find? (fun e => decide (rank d e.1 = rank d e.2))).map Prod.fst) =
      (d.pivot zero).val := by
  obtain ⟨r,hr⟩ := hd.labels (d.walkNet zero zero) (fun _ => 0)
  have eq : Indexed.Data.internalEdge zero r.rank =
      fun e => decide (rank d e.1 = rank d e.2) := by
    funext e
    simp [Indexed.Data.internalEdge,zero,tied hd r]
  rw [Indexed.Data.pivot,Code.val_bind,hr,Code.val_back,eq]
  generalize d.es = L
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : rank d x.1 = rank d x.2
    · simp [h]
    simp [h,ih]

theorem lower_detail (d : Indexed.Data V) :
    46*d.vs.length + 9*d.es.length + 39 ≤ (d.pivot zero).time := by
  simp only [Indexed.Data.pivot,Indexed.Data.labels,Code.time_bind,Code.time_back,
    RamScc.program,RamScc.time_programFrom,Code.time_size,Code.val_size,
    Indexed.Data.nodes_length,Indexed.Data.wires_length]
  omega

theorem lower (d : Indexed.Data V) : 9*d.vol ≤ (d.pivot zero).time := by
  have := lower_detail d
  unfold Indexed.Data.vol
  omega

end Graph

/-! ## The scan of the arc array -/

/-- With zero reserved for failure, even vertex key zero can be returned. -/
def encode (key : V → ℕ) : Option V → ℕ
  | none => 0
  | some v => key v + 1

/-- Register 2 walks the arc array up to register 3, and register 4
points at the rank bank. Register 5 retains the tail key while 6 and
7 fetch the two rank words. The only exits are 12 and 13. -/
def program : Program .standard 8 := [
  .branch (.eq 2 3) 13, .op (.load 5 2), .op (.bin .add 2 2 1),
  .op (.load 7 2), .op (.bin .add 2 2 1), .op (.bin .add 6 4 5),
  .op (.load 6 6), .op (.bin .add 7 4 7), .op (.load 7 7),
  .branch (.eq 6 7) 11, .jump 0, .op (.bin .add 5 5 1), .halt 5, .halt 0]

theorem fixed : program.length = 14 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def ticks (r : V → ℕ) : List (V × V) → ℕ
  | [] => 2
  | (u,v)::L => if r u = r v then 12 else 11 + ticks r L

/-- The unsuccessful prefix determines the running time. -/
theorem ticks_eq (r : V → ℕ) (L : List (V × V)) :
    ticks r L =
      11*(L.takeWhile (fun e => !decide (r e.1 = r e.2))).length +
      if (L.find? (fun e => decide (r e.1 = r e.2))).isSome then 12 else 2 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rcases e with ⟨u,v⟩
    by_cases h : r u = r v
    · simp [ticks,h]
    have skip : ((u,v)::L).find? (fun e => decide (r e.1 = r e.2)) =
        L.find? (fun e => decide (r e.1 = r e.2)) := by simp [h]
    rw [ticks,if_neg h,ih,skip]
    simp [h,Nat.mul_add]
    omega

def cost [DecidableEq V] (d : Indexed.Data V) := ticks (rank d) d.es

theorem cost_le [DecidableEq V] (d : Indexed.Data V) :
    cost d ≤ 11*d.es.length+2 := by
  unfold cost
  generalize d.es = L
  induction L with
  | nil => exact le_rfl
  | cons e L ih =>
    rcases e with ⟨u,v⟩
    rw [ticks,List.length_cons]
    split <;> omega

theorem cost_vol [DecidableEq V] (d : Indexed.Data V) : cost d ≤ 32*d.vol := by
  have := cost_le d
  unfold Indexed.Data.vol
  omega

private def regs (M : Mem) (i e b u x y : ℕ) : Data 8 :=
  ⟨![0,1,i,e,b,u,x,y],M⟩

def entry (M : Mem) (d : Indexed.Data V) (q b : ℕ) : Data 8 :=
  let i := 8*q+2*d.vs.length
  regs M i (i+2*d.es.length) b 0 0 0

private theorem eqRegs {x y : Data 8} (h : ∀ r, x.regs r = y.regs r)
    (m : x.mem = y.mem) : x = y :=
  Data.ext (funext h) m

variable {i e u x y v a c : ℕ}

private theorem load {s t : Data 8} {pc : ℕ} (f g : Fin 8)
    (hp : program[pc]? = some (.op (.load f g))) (ht : s.set f (s.mem (s.regs g)) = t) :
    Next w program ⟨pc,s⟩ ⟨pc+1,t⟩ := by
  refine step_op (s := ⟨pc,s⟩) hp ?_
  rw [Op.eval_load,ht]

private theorem add {s t : Data 8} {pc : ℕ} (f g h : Fin 8)
    (hp : program[pc]? = some (.op (.bin .add f g h)))
    (hf : Fits w (s.regs g+s.regs h)) (ht : s.set f (s.regs g+s.regs h) = t) :
    Next w program ⟨pc,s⟩ ⟨pc+1,t⟩ := by
  refine step_op (s := ⟨pc,s⟩) hp ?_
  rw [Op.eval_bin,show BinOp.add.eval _ _ = s.regs g+s.regs h from rfl,Data.put_of_fits hf,ht]

private theorem record (h : i+2 ≤ e) (he : Fits w e) (hu : M i = u) (hv : M (i+1) = v)
    (fu : Fits w (b+u)) (fv : Fits w (b+v)) (ru : M (b+u) = a) (rv : M (b+v) = c) :
    Runs w program ⟨0,regs M i e b p x y⟩ ⟨9,regs M (i+2) e b u a c⟩ 9 := by
  let z := regs M i e b p x y
  have h0 : Next w program ⟨0,z⟩ ⟨1,z⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 13) rfl,if_neg (show ¬(Cond.eq 2 3).Holds z from
      (show i ≠ e by omega))]
  have h1 : Next w program ⟨1,z⟩ ⟨2,regs M i e b u x y⟩ := by
    refine load 5 2 rfl ?_
    rw [show z.mem (z.regs 2) = u from hu]
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h2 : Next w program ⟨2,regs M i e b u x y⟩ ⟨3,regs M (i+1) e b u x y⟩ := by
    refine add 2 2 1 rfl (he.of_le (show i+1 ≤ e by omega)) ?_
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h3 : Next w program ⟨3,regs M (i+1) e b u x y⟩ ⟨4,regs M (i+1) e b u x v⟩ := by
    refine load 7 2 rfl ?_
    rw [show (regs M (i+1) e b u x y).mem ((regs M (i+1) e b u x y).regs 2) = v from hv]
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h4 : Next w program ⟨4,regs M (i+1) e b u x v⟩ ⟨5,regs M (i+2) e b u x v⟩ := by
    refine add 2 2 1 rfl (he.of_le h) ?_
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h5 : Next w program ⟨5,regs M (i+2) e b u x v⟩ ⟨6,regs M (i+2) e b u (b+u) v⟩ := by
    refine add 6 4 5 rfl fu ?_
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h6 : Next w program ⟨6,regs M (i+2) e b u (b+u) v⟩ ⟨7,regs M (i+2) e b u a v⟩ := by
    refine load 6 6 rfl ?_
    change (regs _ _ _ _ _ _ _).set 6 (M (b+u)) = _
    rw [ru]
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h7 : Next w program ⟨7,regs M (i+2) e b u a v⟩ ⟨8,regs M (i+2) e b u a (b+v)⟩ := by
    refine add 7 4 7 rfl fv ?_
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h8 : Next w program ⟨8,regs M (i+2) e b u a (b+v)⟩ ⟨9,regs M (i+2) e b u a c⟩ := by
    refine load 7 7 rfl ?_
    change (regs _ _ _ _ _ _ _).set 7 (M (b+v)) = _
    rw [rv]
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have go : Runs w program ⟨0,z⟩ ⟨1,z⟩ 1 := .single h0
  exact (((((((go.trans (.single h1)).trans (.single h2)).trans
    (.single h3)).trans (.single h4)).trans (.single h5)).trans (.single h6)).trans
    (.single h7)).trans (.single h8)

/-- The state immediately before the halt has the same memory and
the exact answer and instruction count, including the final halt. -/
private theorem loop (r : V → ℕ) (L : List (V × V)) (hn : Keys.Names key q)
    (hf : Fits w (b+q)) (he : Fits w e) (hlen : i+2*L.length = e)
    (hg : Block.HoldsList i (Induce.words key L) M)
    (hr : ∀ v, M (b+key v) = r v + 1) (p x y : ℕ) :
    ∃ z t, Runs w program ⟨0,regs M i e b p x y⟩ z t ∧ z.data.mem = M ∧
      step w program z = .halt (encode key ((L.find? (fun f => decide (r f.1 = r f.2))).map Prod.fst)) ∧
      t+1 = ticks r L := by
  induction L generalizing i p x y with
  | nil =>
    have : i = e := by simpa using hlen
    subst i
    let z := regs M e e b p x y
    refine ⟨⟨13,z⟩,1,.single ?_,rfl,step_halt (i := 0) (s := ⟨13,z⟩) rfl,rfl⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 13) rfl,if_pos (by rfl)]
  | cons f L ih =>
    rcases f with ⟨u,v⟩
    rw [List.length_cons] at hlen
    obtain ⟨hu,hv,ht⟩ := (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    have fu := hn.lt u
    have fv := hn.lt v
    let z := regs M (i+2) e b (key u) (r u+1) (r v+1)
    have rd : Runs w program ⟨0,regs M i e b p x y⟩ ⟨9,z⟩ 9 :=
      record (by omega) he hu hv (hf.of_le (by omega)) (hf.of_le (by omega)) (hr u) (hr v)
    by_cases h : r u = r v
    · have hit : Next w program ⟨9,z⟩ ⟨11,z⟩ := by
        unfold Next
        rw [step_branch (c := .eq 6 7) (t := 11) rfl,if_pos
          (show (Cond.eq 6 7).Holds z from congrArg Nat.succ h)]
      let w' := regs M (i+2) e b (key u+1) (r u+1) (r v+1)
      have out : Next w program ⟨11,z⟩ ⟨12,w'⟩ := by
        refine add 5 5 1 rfl (hf.of_le (show key u+1 ≤ b+q by omega)) ?_
        refine eqRegs ?_ rfl
        intro t; fin_cases t <;> rfl
      refine ⟨⟨12,w'⟩,11,(rd.trans (.single hit)).trans (.single out),rfl,?_,by simp [ticks,h]⟩
      simp only [List.find?_cons,h,decide_true,Option.map_some,encode]
      exact step_halt (s := ⟨12,w'⟩) (i := 5) rfl
    · have miss : Next w program ⟨9,z⟩ ⟨10,z⟩ := by
        unfold Next
        rw [step_branch (c := .eq 6 7) (t := 11) rfl,if_neg
          (show ¬(Cond.eq 6 7).Holds z from fun e => h (Nat.succ.inj e))]
      have back : Next w program ⟨10,z⟩ ⟨0,z⟩ := step_jump (s := ⟨10,z⟩) rfl
      obtain ⟨s,t,go,unchanged,halt,count⟩ := ih (i := i+2) (by omega) ht (key u) (r u+1) (r v+1)
      refine ⟨s,11+t,((rd.trans (.single miss)).trans (.single back)).trans go,unchanged,?_,?_⟩
      · simpa [h] using halt
      · rw [ticks,if_neg h]
        omega

/-- No instruction in the scan can change memory, even between records. -/
private theorem unchanged {s t : State 8} (h : Next w program s t) :
    t.data.mem = s.data.mem := by
  unfold Next step at h
  split at h
  · cases h
  · next o pc =>
    split at h
    · next z hz =>
      cases h
      cases o with
      | const =>
        obtain ⟨_,rfl⟩ := Data.put_eq_some.mp hz
        rfl
      | alu =>
        obtain ⟨_,_,_,rfl⟩ := Op.eval_alu_eq_some.mp hz
        rfl
      | store =>
        have impossible := List.mem_of_getElem? pc
        simp [program,Op.bin] at impossible
      | copy | load => cases hz; rfl
    · cases h
  all_goals cases h <;> rfl

theorem read_only {s t : State 8} {n : ℕ} (h : Runs w program s t n) :
    t.data.mem = s.data.mem := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ next ih => exact (unchanged next).trans ih

theorem bounded (hv : d.vol ≤ q) (hw : Slots.Words w M) (he : Fits w (b+q))
    (hq : 14*q ≤ b) {s : State 8} {t : ℕ}
    (go : Runs w program ⟨0,entry M d q b⟩ s t) : s.data.Bounded w := by
  unfold Indexed.Data.vol at hv
  apply go.bounded
  refine ⟨?_,hw⟩
  intro r
  fin_cases r <;> apply he.of_le <;> simp [entry,regs] <;> omega

variable [Fintype V] [DecidableEq V]

/-- A trace up to the final halt, with bounded data at entry. -/
structure Scanned (w : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (q b : ℕ) : Prop where
  start : (entry M d q b).Bounded w
  trace : ∃ z t, Runs w program ⟨0,entry M d q b⟩ z t ∧ z.data.mem = M ∧
    step w program z = .halt (encode key (d.pivot zero).val) ∧ t+1 = cost d

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hw : Slots.Words w M) (he : Fits w (b+q)) (hq : 14*q ≤ b)
    (hg : Slots.GraphAt M key d (8*q)) (hr : ∀ v, M (b+key v) = rank d v + 1) :
    Scanned w M key d q b := by
  have hm := (Block.holdsList_append_iff.mp hg).2
  rw [Induce.length_vertices] at hm
  refine ⟨bounded hv hw he hq (.refl _),?_⟩
  have fit : Fits w (8*q+2*d.vs.length+2*d.es.length) :=
    he.of_le (by unfold Indexed.Data.vol at hv; omega)
  rw [← pivot_eq hd]
  exact loop (rank d) d.es hn he fit rfl hm hr 0 0 0

theorem Scanned.halt (s : Scanned w M key d q b) :
    run w program (cost d) ⟨0,entry M d q b⟩ =
      some (encode key (d.pivot zero).val,cost d) := by
  obtain ⟨z,t,go,_,halt,count⟩ := s.trace
  rw [← count]
  exact (Executes.of_runs go (Executes.halt halt)).run_eq

end DFVS.Flat.PivotScan
