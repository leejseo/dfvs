import LinkBack
import LinkGuard
import FlowFee

/-!
# A single linked flow-table program

The flag of the forward search is a physical branch input. A failure
skips the reversal, its two row scans and its search. A success leaves
the flow and both parent arrays in the same physical memory.
-/
namespace DFVS.Flat.LinkTables
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width WritesIn)
open Indexed (Mask)
open LinkBanks (Loc StateAt)
open LinkFlow (Regs Keeps)
open Pivot (base)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {key : V → ℕ} {W S T U I D : Mask V} {q k j : ℕ} {x y z : Data 48}

def success := LinkBack.back.seq (Segment.assignments [.const 25 1])
def tables := (LinkWires.emit.seq LinkForward.forward).seq (LinkGuard.onSuccess success)

theorem good : tables.Good :=
  (LinkWires.good.seq LinkForward.good).seq
    (LinkGuard.good (LinkBack.good.seq (Segment.assignments_good _)))

theorem size : tables.size = 941 := rfl

def cost (d : Indexed.Data V) (W S T U : Mask V) (k : ℕ) (I D : Mask V) :=
  LinkWires.time d + LinkForward.cost d k + 2 +
  if (d.flowTables W S T U k I D).val.isSome then LinkBack.cost d + 1 else 0

theorem cost_le (d : Indexed.Data V) (W S T U : Mask V) (k : ℕ) (I D : Mask V) :
    cost d W S T U k I D ≤ 60*(d.flowTables W S T U k I D).time + 169 := by
  have h := FlowFee.charge_le_thirty d W S T U k I D
  rw [FlowFee.charge,FlowFee.build_eq] at h
  unfold cost LinkForward.cost LinkBack.cost LinkWires.time
  unfold FlowFee.one at h
  unfold FlowCall.cost
  split_ifs at * <;> omega

theorem keep {i : Fin 48} {v : ℕ} (y : Data 48) (h : i.val < 26) :
    Keeps y (y.set i v) := fun r hr => Function.update_of_ne (by omega) _ _

structure Result (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (W S T U I D : Mask V) : Prop where
  out : StateAt z d key q k j
  flag : z.regs 25 = (d.flowTables W S T U k I D).val.isSome.toNat
  nodes : NetFlow.diag q key d z.mem
  wires : NetFlow.trip q key d (d.net W S T U k I D) z.mem
  frame : WritesIn y.mem z.mem (base q) (base q+180*q)
  payload : ∀ a, (d.flowTables W S T U k I D).val = some a →
    LinkBack.Reversed z d q ∧ NetFlow.Tables q z.mem key d a

theorem enter (f : LinkForward.Result x y d key q k j W S T U I D) :
    LinkForward.Result x (y.set 0 0) d key q k j W S T U I D :=
  ⟨⟨LinkForward.same f.out.toLoc (keep y (by decide)),f.out.words,f.out.graph⟩,
    Regs.frame f.pos (keep y (by decide)),f.flag,f.nodes,f.wires,f.frame,f.calls⟩

theorem execute (s : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q)
    (hw : BankAt y.mem key W 0) (hs : BankAt y.mem key S q)
    (ht : BankAt y.mem key T (2*q)) (hu : BankAt y.mem key U (3*q))
    (hi : BankAt y.mem key I (4*q)) (hd' : BankAt y.mem key D (5*q)) :
    ∃ z t, tables.RunsTo (width q) y z t ∧ t ≤ cost d W S T U k I D ∧
      Result y z d key q k j W S T U I D := by
  obtain ⟨u,r,m⟩ := LinkWires.execute s hd hn hv hk hw hs ht hu hi hd'
  obtain ⟨v,l,t,le,f⟩ := LinkForward.execute m hd hn hv hk
  have frame : WritesIn y.mem v.mem (base q) (base q+180*q) :=
    (m.frame.widen le_rfl (by omega)).trans (f.frame.widen (by omega) le_rfl)
  have u' := enter f
  have val := f.flag
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  cases he : (d.flowTables W S T U k I D).val with
  | none =>
    rw [he] at val
    have run := (r.seq t).seq (LinkGuard.skip success val)
    refine ⟨v.set 0 0,_,run,?_,u'.out,u'.flag,u'.nodes,u'.wires,frame,?_⟩
    · simp only [cost,he,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      omega
    intro a ha
    simp [he] at ha
  | some a =>
    rw [he] at val
    have nz : v.regs 25 ≠ 0 := by rw [val]; simp
    obtain ⟨b,l',t',le',g⟩ := LinkBack.execute u' hd hn hv he
    have one : Fits (width q) 1 := (Pivot.room hq).of_le (by omega)
    have run := (r.seq t).seq (LinkGuard.enter nz (t'.seq (LinkGuard.set 25 1 one b)))
    have fr : Keeps b (b.set 25 1) := keep b (by decide)
    refine ⟨b.set 25 1,_,run,?_,⟨LinkForward.same g.out.toLoc fr,g.out.words,g.out.graph⟩,
      ?_,g.nodes,g.wires,frame.trans (g.frame.widen (by omega) le_rfl),?_⟩
    · simp only [cost,he,Option.isSome_some,↓reduceIte]
      omega
    · rw [he]; rfl
    intro a' ha
    rw [he] at ha
    cases ha
    exact ⟨Regs.frame g.pos fr,g.data⟩

end DFVS.Flat.LinkTables
