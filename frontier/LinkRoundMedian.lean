import LinkRound
import LinkMedian

/-! # The complete pair of masks from a raw edge list -/
namespace DFVS.Flat.LinkRoundMedian
open Cslib.WordRAM
open Link (At Segment)
open Slots (width BankAt)
open LinkLaunch (Started)
open InitControl (graph)
open Indexed (zero single diff one Mask)
open LinkRound (Proceed)

variable {n k : ℕ} {es xs : List (Fin n × Fin n)} {y z : Data 48}
  {Q : Program .standard 48}

def entry := LinkRound.entry.seq LinkMedian.finish

theorem good : entry.Good := LinkRound.good.seq LinkMedian.good

theorem size : entry.size = 2698 := rfl

def deadline (q k : ℕ) := (70000*(k+1)+384)*q

theorem execute (hp : ¬Q.ReadsWidth) (code : At Q 0 (entry.code 0))
    (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let W := width q+2
    let s := State.init (r := 48) (Dedup.input es k)
    (¬Proceed es k → ∃ a t, Executes W Q s a t ∧ LinkFront.Status es k a ∧
      t ≤ 369*q) ∧
    (Proceed es k → ∃ xs y p z v t,
      Started es k xs y ∧ LinkSplit.Result y p (graph xs) Fin.val q (min k n) ∧
      ((graph xs).pivot zero).val = some v ∧
      Runs W Q s ⟨entry.size,z⟩ t ∧ t ≤ deadline q k ∧ z.Bounded W ∧
      LinkMedian.Result p z (graph xs) Fin.val q (min k n) (min k n+1)
        v (single v) (diff one (single v))) := by
  intro q W s
  obtain ⟨a,b⟩ := Segment.split (A := LinkRound.entry) (B := LinkMedian.finish) code
  obtain ⟨stop,work⟩ := LinkRound.execute hp a es k
  refine ⟨stop,?_⟩
  intro yes
  obtain ⟨xs,y,p,u,v,t,h,r,root,run,le,hb,f⟩ := work yes
  have hv := LinkFront.vol h
  have names : Keys.Names (@Fin.val n) q := ⟨fun _ _ e => Fin.ext e,fun i => by unfold q; omega⟩
  obtain ⟨z,_,go,time,out⟩ := LinkMedian.execute f (InitControl.valid h.nodup) names hv
  have wide := Runs.mono_width hp (go b) (Nat.le_add_right _ 2)
  refine ⟨xs,y,p,z,v,_,h,r,root,run.trans wide,?_,Runs.bounded wide hb,out⟩
  have bound : ((graph xs).rootPair v (diff one (single v)) (min k n)).time ≤
      700*(k+1)*q := (Indexed.Data.rootPair_time ..).trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (min_le_left k n))) hv)
  change t ≤ LinkRound.deadline q k at le
  rw [show deadline q k = LinkRound.deadline q k + 40*(700*(k+1)*q) by
    unfold deadline LinkRound.deadline; ring]
  exact Nat.add_le_add le (time.trans (Nat.mul_le_mul_left _ bound))

def retry := LinkQuery.again.seq LinkMedian.finish

theorem retry_good : retry.Good := LinkQuery.again_good.seq LinkMedian.good

theorem repeat_query {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {key : V → ℕ} {q j : ℕ} {v : V} {S B : Mask V}
    (h : LinkBanks.StateAt y d key q k j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (a : BankAt y.mem key zero 0) (b : BankAt y.mem key B q)
    (s : BankAt y.mem key S (2*q)) (p : BankAt y.mem key (single v) (3*q)) :
    ∃ z t, retry.RunsTo (width q) y z t ∧ t ≤ 100*(d.rootPair v B k).time ∧
      LinkMedian.Result y z d key q k j v S B := by
  obtain ⟨_,_,go,le,fx⟩ := LinkQuery.retry h hd hn hv hk a b s p
  obtain ⟨z,_,run,time,out⟩ := LinkMedian.execute fx hd hn hv
  exact ⟨z,_,go.seq run,by omega,out⟩

end DFVS.Flat.LinkRoundMedian
