import Account
import PackRoot

/-! # Reading the flat result of the recursive search

The controller and the data programs start from the same input. Each
has its own memory. The list of events relates the two executions.
-/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Indexed.RecControl
variable {n : ℕ} {es : List (Fin n × Fin n)}

def answer (n m : ℕ) (N : Induce.Mem) (flag : ℕ) : Answer (Fin n) :=
  if flag = 1 then some (fun v => decide (N (v.val+7*(n+m+1)) = 1)) else none

theorem readback {m : ℕ} {N : Induce.Mem} {x : Answer (Fin n)}
    (h : Reply N Fin.val x (7*(n+m+1))) : answer n m N (Control.flag x) = x := by
  cases x with
  | none => rfl
  | some f =>
    change some _ = some f
    apply congrArg some
    funext v
    rw [h f rfl v]
    cases f v <;> rfl

theorem joint (he : es.Nodup) (k : ℕ) :
    let t := InitControl.task he k
    let q := n+es.length+1
    let w := InitControl.width n es.length
    ∃ M N y flag, PackRoot.Built es k M ∧
      Path q M N (events t) (64*t.search.time) ∧ Words (width q) N ∧
      Reply N Fin.val t.search.val (7*q) ∧
      Control.Journey w (start t) (InitControl.bank he k) (events t)
        (Control.instructions t-1) (Control.external t) (.done t.search.val) y ∧
      InitControl.Path w (State.init (InitControl.input es k)) ⟨58,y.data⟩
        (InitControl.count n + (Control.instructions t-1)) (Control.external t) ∧
      step w InitControl.program ⟨58,y.data⟩ = .halt flag ∧
      answer n es.length N flag = t.search.val ∧
      Compression.Minimum (InitControl.graph es).rel k
        ⟨(answer n es.length N flag).map Indexed.read,total he k⟩ ∧
      PackRoot.cost n es.length + InitControl.count n + Control.instructions t +
        64*t.search.time ≤ total he k ∧
      total he k ≤ 2^(k*logStar k+270*(k+1))*q ∧ 2^width q ≤ 256*(q*q) := by
  intro t q w
  obtain ⟨M,hp,hm,hg⟩ := PackRoot.build es k
  obtain ⟨N,go,hw,reply⟩ := root_path he k M hm hg
  obtain ⟨y,hj,hc,hf⟩ := InitControl.run he k
  have read := readback reply
  refine ⟨M,N,y,_,hp,go,hw,reply,hj,hc,hf,read,?_,?_,deadline he k,capacity (Nat.succ_pos _)⟩
  · rw [read]
    exact (InitControl.spec he k).1
  · have := PackRoot.cost_le n es.length
    simp only [total,t]
    omega

end DFVS.Flat.Slots
