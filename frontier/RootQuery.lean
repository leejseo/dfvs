import NetMedian
import NetFlow
import FlowFee
import DFVS.RamDivideRoot

/-!
# A root query with a median produced in word memory

The forward run decides whether to perform the backward search.
On success the residual pass uses the final flow in the same array.
Both marks and the component number are read from memory.
-/
namespace DFVS.Flat.RootQuery
open Cut.Net (Node orig node_count)
open Induce (Mem)
open Indexed (Mask Code single diff one zero)
open Slots (Words BankAt GraphAt Keep stride width)

variable {V : Type} {M N : Mem} {q k : ℕ} {key : V → ℕ}
  {d : Indexed.Data V} {v : V} {B X Y : Mask V}

def output (N : Mem) (key : V → ℕ) (q : ℕ) : Mask V × Mask V :=
  (fun u => decide (N (key u+0) = 1),fun u => decide (N (key u+q) = 1))

theorem output_eq (hx : BankAt N key X 0) (hy : BankAt N key Y q) :
    output N key q = (X,Y) := by
  apply Prod.ext
  · funext u
    change decide (N (key u+0) = 1) = X u
    rw [hx u]
    cases X u <;> rfl
  · funext u
    change decide (N (key u+q) = 1) = Y u
    rw [hy u]
    cases Y u <;> rfl

variable [Fintype V] [DecidableEq V]

def network (d : Indexed.Data V) (v : V) (B : Mask V) (k : ℕ) :=
  d.net (diff one B) (single v) zero (single v) k zero zero

def flow (d : Indexed.Data V) (v : V) (B : Mask V) (k : ℕ) :=
  d.flowTables (diff one B) (single v) zero (single v) k zero zero

def labels (d : Indexed.Data V) (v : V) (B : Mask V) (k : ℕ) (z : d.Tables) :=
  d.labels (network d v B k) z.1

def median (d : Indexed.Data V) (v : V) (B : Mask V) (k : ℕ) (z : d.Tables) :=
  RamMedian.program d (labels d v B k z).val z.2.1 z.2.2

theorem value (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ) :
    (d.rootPair v B k).val =
      (flow d v B k).val.map (fun z => (median d v B k z).val) := by
  simp only [Indexed.Data.rootPair,Code.val_bind,hd.materialize,flow,median,labels,network]
  cases (d.flowTables (diff one B) (single v) zero (single v) k zero zero).val <;> rfl

/-- The three initial materializations and four enclosing binds occur
on both paths. The successful path has two additional binds and one
return. The parameter measures only its median call. -/
def amount (d : Indexed.Data V) (v : V) (B : Mask V) (k : ℕ) (fee : d.Tables → ℕ) :=
  3*(2*d.vs.length+1)+4+(flow d v B k).time +
    match (flow d v B k).val with
    | none => 1
    | some z => (labels d v B k z).time+fee z+3

theorem time_eq (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ) :
    (d.rootPair v B k).time =
      amount d v B k (fun z => (median d v B k z).time) := by
  simp only [Indexed.Data.rootPair,Code.time_bind,Indexed.Data.time_materialize,hd.materialize,
    amount,flow,median,labels,network]
  cases (d.flowTables (diff one B) (single v) zero (single v) k zero zero).val <;>
    simp only [Code.time_bind,Code.time_pure] <;> omega

def charge (d : Indexed.Data V) (v : V) (B : Mask V) (k : ℕ) :=
  FlowFee.charge d (diff one B) (single v) zero (single v) k zero zero +
  if (flow d v B k).val.isSome then NetMedian.charge d else 0

theorem charge_le (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ) :
    charge d v B k ≤ 30*(d.rootPair v B k).time := by
  have h : FlowFee.charge d (diff one B) (single v) zero (single v) k zero zero ≤
      30*(flow d v B k).time :=
    FlowFee.charge_le_thirty d (diff one B) (single v) zero (single v) k zero zero
  rw [time_eq hd]
  unfold charge amount
  cases (flow d v B k).val with
  | none => simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]; omega
  | some z =>
    have l : NetMedian.charge d ≤ 16*((labels d v B k z).time+(median d v B k z).time) :=
      NetMedian.charge_sharp d (network d v B k) z.1 z.2.1 z.2.2
    simp only [Option.isSome_some,↓reduceIte]
    omega

structure Trace (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (v : V) (B : Mask V) (k : ℕ) : Prop where
  flowSpec : Indexed.Data.TablesSpec (network d v B k) k (flow d v B k).val
  path : ∃ P, NetFlow.Computed q M P key d (diff one B) (single v) zero (single v) k zero zero ∧
    match (flow d v B k).val with
    | none => N = P
    | some z => NetMedian.Computed q P N key d (network d v B k) z.1 z.2.1 z.2.2

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (v : V) (B : Mask V) (k : ℕ) : Prop where
  budget : k ≤ q
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  result : ∀ X Y, (d.rootPair v B k).val = some (X,Y) →
    BankAt N key X 0 ∧ BankAt N key Y q
  trace : Trace q M N key d v B k

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (v : V) (B : Mask V) :
    ∃ N, Computed q M N key d v B k := by
  have tables : Indexed.Data.TablesSpec (network d v B k) k (flow d v B k).val :=
    hd.flowTables_spec (diff one B) (single v) zero (single v) k zero zero
  obtain ⟨P,f⟩ := NetFlow.execute hd hn hv hk hm hg (diff one B) (single v) zero (single v) zero zero
  have eq := value hd v B k
  cases hf : (flow d v B k).val with
  | none =>
    rw [hf,Option.map_none] at eq
    exact ⟨P,hk,f.words,f.graph,f.keep,by simp [eq],tables,P,f,by rw [hf]⟩
  | some z =>
    rw [hf,Option.map_some] at eq
    have t := f.payload z hf
    obtain ⟨N,call⟩ := NetMedian.execute (g := network d v B k) hd hn hv f.words f.graph
      f.nodes f.wires t.flow t.src t.dst
    refine ⟨N,hk,call.words,call.graph,f.keep.trans call.keep,?_,tables,P,f,?_⟩
    · intro X Y h
      have he := Option.some.inj (eq.symm.trans h)
      obtain ⟨hx,hy⟩ := Prod.mk.inj (show ((median d v B k z).val.1,
        (median d v B k z).val.2) = (X,Y) from he)
      rw [← hx,← hy]
      exact ⟨call.left,call.right⟩
    · rw [hf]
      exact call

/-- Reading the two banks on the successful flow branch suffices to
replace the indexed return value in later calls. Failure has no payload. -/
theorem Computed.read (h : Computed q M N key d v B k) (hd : d.Valid) :
    (flow d v B k).val.map (fun _ => output N key q) = (d.rootPair v B k).val := by
  have eq := value hd v B k
  cases hf : (flow d v B k).val with
  | none => simp [eq,hf]
  | some z =>
    rw [hf,Option.map_some] at eq
    obtain ⟨hx,hy⟩ := h.result _ _ eq
    rw [Option.map_some,eq]
    exact congrArg some (output_eq hx hy)

theorem Computed.at_root (h : Computed q M N key d v B k) (hd : d.Valid) :
    Indexed.AtRoot d.graph v (Indexed.read B) k
      ((flow d v B k).val.map (fun _ => output N key q)) := by
  erw [h.read hd]
  exact hd.rootPair v B k

end DFVS.Flat.RootQuery
