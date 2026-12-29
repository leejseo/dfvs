import Joint
import Dedup

/-! # Starting the recursive data path on an arbitrary list of arcs

After removing repetitions we keep the original address scale. Only
the count of distinct arcs is needed by the controller. The endpoints
stay in the data memory that the scan returned.
-/
namespace DFVS.Flat.Raw
open Cslib.WordRAM Indexed.RecControl Slots
open Induce (Mem)
open InitControl (graph endpoints task)
variable {n m k q : ℕ} {es xs : List (Fin n × Fin n)} {M N : Mem}

def header (n m k : ℕ) := [n,m,min k n]

def bank (hx : xs.Nodup) (k : ℕ) := Control.initial (task hx k)
  (Data.init (r := 12) (header n xs.length k)).mem

theorem controller (hx : xs.Nodup) (k : ℕ) :
    let t := task hx k
    let w := InitControl.width n xs.length
    ∃ y, Control.Journey w (start t) (bank hx k) (events t)
        (Control.instructions t-1) (Control.external t) (.done t.search.val) y ∧
      InitControl.Path w (State.init (header n xs.length k)) ⟨58,y.data⟩
        (InitControl.count n + (Control.instructions t-1)) (Control.external t) ∧
      step w InitControl.program ⟨58,y.data⟩ = .halt (Control.flag t.search.val) := by
  let w := InitControl.width n xs.length
  have fit := InitControl.fits n xs.length
  have hi : InputFits w (header n xs.length k) := by
    constructor
    · exact fit.of_le (show 3 ≤ _ by omega)
    intro v hv
    simp only [header,List.mem_cons,List.not_mem_nil] at hv
    rcases hv with rfl|rfl|rfl|h <;> first | contradiction | exact fit.of_le (by omega)
  have boot : Runs w InitControl.program (State.init (header n xs.length k))
      ⟨12,(bank hx k).data⟩ (InitControl.count n) := by
    unfold bank Control.initial
    rw [InitControl.task_fuel,InitControl.task_test]
    exact InitControl.setup_runs [] fit (min_le_right k n)
  obtain ⟨y,h,_,_,halt⟩ := Control.controller (task hx k) _ (InitControl.control_fits hx k)
    (Data.Bounded.init (r := 12) hi).2
  have path := (InitControl.Path.run boot).trans (InitControl.journey h)
  rw [Nat.zero_add] at path
  refine ⟨y,h,path,?_⟩
  have hl := InitControl.relocated_step w ⟨46,y.data⟩
  rw [halt] at hl
  exact hl

def diagonal (q n : ℕ) (B : Mem) : State 6 :=
  ⟨49,(Copy.Bank.mk B 0 n (8*q) 8).data⟩

structure Built (q m : ℕ) (xs : List (Fin n × Fin n)) (M N : Mem) : Prop where
  trace : ∃ B, Copy.Copied (width q) M B (4+2*m) (8*q+2*n) (endpoints xs) ∧
    Runs (width q) PackRoot.program (diagonal q n B)
      ⟨56,(Copy.Bank.mk N n n (8*q+2*n) 8).data⟩ (7*n+1) ∧
    run (width q) PackRoot.program (7*n+2) (diagonal q n B) = some (8*q+2*n,7*n+2)

theorem build (h : xs.length ≤ m) (hq : n+m+1 = q)
    (hm : Words (width q) M) (he : Block.HoldsList (4+2*m) (endpoints xs) M) :
    ∃ N, Built q m xs M N ∧ Words (width q) N ∧ GraphAt N Fin.val (graph xs) (8*q) := by
  have fit : Fits (width q) (14*q) := by
    simpa [stride] using room (q := q) (by omega) (Nat.zero_le (2*q))
  have len := InitControl.endpoints_length xs
  obtain ⟨B,copy⟩ := Copy.copy (j := 8*q+2*n) he (.inl (by omega))
    (fit.of_le (by omega)) (fit.of_le (by omega))
  obtain ⟨N,written,go⟩ := PackRoot.diagonal (i := 8*q) (a := 0) B (List.finRange n)
    (fit.of_le (by omega)) (fit.of_le (by simp only [List.length_finRange]; omega))
    (by simp) (by intro t ht; simp)
  rw [List.length_finRange] at go
  have diag : Induce.Writes B (8*q) (Induce.vertices Fin.val (graph xs)) N := written
  have verts : (Induce.vertices Fin.val (graph xs)).length = 2*n := by simp [graph]
  refine ⟨N,⟨B,copy,go,?_⟩,?_,?_⟩
  · let y := (Copy.Bank.mk N n n (8*q+2*n) 8).data
    have stop : step (width q) PackRoot.program ⟨56,y⟩ = .halt (8*q+2*n) :=
      step_halt (s := ⟨56,y⟩) (i := 4) rfl
    exact (Executes.of_runs go (Executes.halt stop)).run_eq
  · have bw := copy.fits hm (fit.of_le (by omega))
    have init : (diagonal q n B).data.Bounded (width q) := by
      refine ⟨?_,bw⟩
      intro r
      fin_cases r <;> apply fit.of_le <;> simp [diagonal,Copy.Bank.data] <;> omega
    exact (go.bounded init).2
  · apply diag.held.append
    rw [verts,PackRoot.arcs_eq]
    exact copy.written.held.frame (fun z hz _ => diag.away z (.inr (by omega)))

theorem path (hx : xs.Nodup) (k : ℕ) (hq : n+xs.length+1 ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M Fin.val (graph xs) (8*q)) :
    let t := task hx k
    ∃ N, Path q M N (events t) (64*t.search.time) ∧ Words (width q) N ∧
      Reply N Fin.val t.search.val (7*q) := by
  intro t
  have hv : t.d.vol ≤ q := by
    change (graph xs).vol ≤ _
    simpa [graph,Indexed.Data.vol] using hq
  have hn : Keys.Names (@Fin.val n) q :=
    ⟨fun _ _ h => Fin.ext h,fun v => by omega⟩
  have hf : t.fuel ≤ 2*q := by
    rw [show t = task hx k from rfl,InitControl.task_fuel]
    unfold InitControl.fuel
    omega
  have pos : 0 < q := by omega
  obtain ⟨N,go,hw,_,hr⟩ := schedule t hn hv ((min_le_right k n).trans (by omega))
    le_rfl (room pos hf) (high pos hf) M hm hg
  exact ⟨N,go.seq (.halt _),hw,hr⟩


def total (m : ℕ) (hx : xs.Nodup) (k : ℕ) :=
  let t := task hx k
  64*(n+m+1) + InitControl.count n + Control.instructions t + 64*t.search.time

theorem deadline (hx : xs.Nodup) (k : ℕ) (h : xs.length ≤ m) :
    total m hx k ≤ 2^(k*logStar k+270*(k+1))*(n+m+1) := by
  have base := Slots.deadline hx k
  have extra : 64*(m-xs.length) ≤ 2^(k*logStar k+270*(k+1))*(m-xs.length) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 6 ≤ k*logStar k+270*(k+1) by omega))
  have a := Nat.add_le_add base extra
  rw [← Nat.mul_add,show n+xs.length+1+(m-xs.length) = n+m+1 by omega] at a
  simp only [total,Slots.total] at a ⊢
  omega

theorem minimum (hx : xs.Nodup) (he : ∀ e, e ∈ xs ↔ e ∈ es) (k : ℕ)
    {flag : ℕ} (h : answer n es.length N flag = (task hx k).search.val) :
    Compression.Minimum (Indexed.relation n es) k
      ⟨(answer n es.length N flag).map Indexed.read,total es.length hx k⟩ := by
  have rel : (graph xs).rel = Indexed.relation n es := by
    funext u v
    exact propext (he (u,v))
  rw [← rel,h]
  exact (InitControl.spec hx k).1

/-- A repeated input arc needs no promise on the part of the caller.
The only input sent to the separate controller is a three-word header.
Summing the subroutine charges does not count register handoffs. -/
theorem solver (es : List (Fin n × Fin n)) (k : ℕ) :
    let m := es.length
    let q := n+m+1
    ∃ (xs : List (Fin n × Fin n)) (A M N : Mem) (y : Control.Bank) (flag : ℕ) (hx : xs.Nodup),
      let t := task hx k
      let w := InitControl.width n xs.length
      Dedup.Prepared es k xs A ∧
      run (width q) Dedup.program (Dedup.cost m xs.length) (State.init (Dedup.input es k)) =
        some (xs.length,Dedup.cost m xs.length) ∧
      (∀ e, e ∈ xs ↔ e ∈ es) ∧ Built q m xs A M ∧
      GraphAt M Fin.val (graph xs) (8*q) ∧
      Path q M N (events t) (64*t.search.time) ∧ Words (width q) N ∧
      Control.Journey w (start t) (bank hx k) (events t)
        (Control.instructions t-1) (Control.external t) (.done t.search.val) y ∧
      InitControl.Path w (State.init [A 1,xs.length,A 3]) ⟨58,y.data⟩
        (InitControl.count n + (Control.instructions t-1)) (Control.external t) ∧
      step w InitControl.program ⟨58,y.data⟩ = .halt flag ∧
      answer n m N flag = t.search.val ∧
      Compression.Minimum (Indexed.relation n es) k
        ⟨(answer n m N flag).map Indexed.read,total m hx k⟩ ∧
      Dedup.cost m xs.length + (12*xs.length+2) + (7*n+2) + InitControl.count n +
        Control.instructions t + 64*t.search.time ≤ total m hx k ∧
      total m hx k ≤ 2^(k*logStar k+270*(k+1))*q ∧ 2^width q ≤ 256*(q*q) := by
  intro m q
  obtain ⟨xs,A,scan,hx,he,len⟩ := Dedup.execute es k
  obtain ⟨M,copy,hm,hg⟩ := build len rfl scan.words scan.output
  obtain ⟨N,go,hn,reply⟩ := path hx k (by omega) hm hg
  obtain ⟨y,trip,control,stop⟩ := controller hx k
  have read := readback reply
  refine ⟨xs,A,M,N,y,_,hx,scan,scan.halt,he,copy,hg,go,hn,trip,?_,stop,read,
    minimum hx he k read,?_,deadline hx k len,capacity (Nat.succ_pos _)⟩
  · rw [scan.header.1,scan.header.2.2]
    exact control
  · simp only [total,Dedup.cost,m]
    omega

end DFVS.Flat.Raw
