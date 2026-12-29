import LinkFront
import LinkQuery

/-!
# One raw-input program through the first flow computation

The first two halts are definitive. On a cyclic positive-budget input
the next instruction has access to the complete physical query result.
-/
namespace DFVS.Flat.LinkRound
open Cslib.WordRAM
open Link (At Segment)
open Slots (width)
open LinkLaunch (Started)
open InitControl (graph)
open Indexed (zero single diff one)
open RootQuery (flow)

variable {n k : ℕ} {es xs : List (Fin n × Fin n)} {y z : Data 48}
  {Q : Program .standard 48}

def entry := LinkFront.opening.seq LinkQuery.beginRound

theorem good : entry.Good := LinkFront.good.seq LinkQuery.good

theorem size : entry.size = 2061 := rfl

def deadline (q k : ℕ) := (42000*(k+1)+384)*q

def Proceed (es : List (Fin n × Fin n)) (k : ℕ) :=
  0 < k ∧ ¬FVS (Indexed.relation n es) ∅

theorem dispatch (h : Started es k xs y)
    (r : LinkSplit.Result y z (graph xs) Fin.val (n+es.length+1) (min k n))
    (hn : 0 < n) (proceed : Proceed es k) :
    0 < min k n ∧ ∃ v, ((graph xs).pivot zero).val = some v := by
  refine ⟨lt_min proceed.1 hn,?_⟩
  have s := LinkFront.status h r hn
  rcases s with ⟨h,_⟩|⟨_,a⟩
  · exact (proceed.2 h).elim
  rw [if_neg proceed.1.ne',r.flag] at a
  cases e : ((graph xs).pivot zero).val with
  | none => rw [e,SplitStart.status] at a; have := proceed.1; omega
  | some v => exact ⟨v,rfl⟩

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
      LinkQuery.Reached p z (graph xs) Fin.val q (min k n) (min k n+1)
        v (single v) (diff one (single v))) := by
  intro q W s
  obtain ⟨a,b⟩ := Segment.split (A := LinkFront.opening) (B := LinkQuery.beginRound) code
  obtain ⟨xs,y,h,stop,ready⟩ := LinkFront.execute hp a es k
  by_cases hn : n = 0
  · have hv : FVS (Indexed.relation n es) ∅ := fun v => by have := v.isLt; omega
    refine ⟨fun _ => ⟨1,_,stop hn,.inl ⟨hv,rfl⟩,?_⟩,fun p => (p.2 hv).elim⟩
    have := LinkDispatch.time_le (n := n) h.length
    unfold q
    omega
  have pos := Nat.pos_of_ne_zero hn
  obtain ⟨p,l,run,le,hb,r,_⟩ := ready pos
  constructor
  · intro no
    have status := LinkFront.status h r pos
    have small : p.regs 14 ≤ 1 := by
      rcases status with ⟨_,f⟩|⟨hv,f⟩
      · omega
      have hk : k = 0 := by by_contra! h; exact no ⟨Nat.pos_of_ne_zero h,hv⟩
      simp [f,hk]
    have ho : Fits W 1 := (Pivot.room (q := q) (Nat.succ_pos _)).of_le (by omega)
      |>.mono (Nat.le_add_right _ 2)
    exact ⟨_,_,Executes.of_runs run (LinkQuery.stop ho b small),status,by unfold q; omega⟩
  intro yes
  obtain ⟨hk,v,root⟩ := dispatch h r pos yes
  have hv := LinkFront.vol h
  have names : Keys.Names (@Fin.val n) q := ⟨fun _ _ e => Fin.ext e,fun i => by unfold q; omega⟩
  obtain ⟨z,t,work,time,out⟩ :=
    LinkQuery.execute r (InitControl.valid h.nodup) names hv (by omega) hk root
  have wide := Runs.mono_width hp (work b) (Nat.le_add_right _ 2)
  refine ⟨xs,y,p,z,v,_,h,r,root,run.trans wide,?_,Runs.bounded wide hb,out⟩
  have rootTime := Indexed.Data.rootPair_time (graph xs) v (diff one (single v)) (min k n)
  have bound : ((graph xs).rootPair v (diff one (single v)) (min k n)).time ≤
      700*(k+1)*q := rootTime.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (min_le_left k n))) hv)
  unfold deadline
  rw [Nat.add_mul,show 42000*(k+1)*q = 60*(700*(k+1)*q) by ring]
  change l+1 ≤ 366*q at le
  have : 0 < q := Nat.succ_pos _
  omega

end DFVS.Flat.LinkRound
