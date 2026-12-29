import FuseStep

/-! # A port-free run producing all the maximum digits -/
namespace DFVS.Flat.FuseStep
open Cslib.WordRAM
open Relocate
open Induce (Mem Writes)
open Slots (Words)
open RowControl (Bank Cache Trace)
open RadixStep (Request)

variable {w p q j k t h b u v : ℕ} {x y : Bank} {c : Cache}
  {M N : Mem} {a : Profile h b}

theorem fuse (tr : Trace w c M j p x N k q y t) (z : Reg 13) :
    j ≤ k ∧ ∃ d s, s ≤ t+15*(k-j) ∧
      Runs w program (atRow c M j p x z) (atRow c N k q y d) s := by
  induction tr generalizing z with
  | steps go => exact ⟨le_rfl,z,_,Nat.le_add_right _ _,quiet z go⟩
  | @issue M j p x r sig write inc =>
    obtain ⟨b,place,go⟩ := enter (w := w) z c M j sig
    obtain ⟨d,s,le,run⟩ := scalar place z sig write inc rfl
    exact ⟨Nat.le_succ _,d,s+1,by omega,.head _ _ _ _ go run⟩
  | seq _ _ ih it =>
    obtain ⟨ha,r,s,hs,h⟩ := ih z
    obtain ⟨hb,d,n,hn,l⟩ := it r
    exact ⟨ha.trans hb,d,s+n,by omega,h.trans l⟩

def start (M : Mem) (h j u v H L r : ℕ) (z : Reg 13) :=
  atRow ⟨u,v,H,L,r⟩ M j 0 (RowControl.entry h) z

def cost (a : Profile h b) := RowControl.charge a + 15*(TicketSupply.supply a).val.length

structure Filled (w j u v : ℕ) (M N : Mem) (a : Profile h b) : Prop where
  words : Words w N
  writes : Writes M j (TicketSupply.supply a).val N
  init : ∀ z : Reg 13, (∀ i, Fits w (z i)) →
    (start M h j u v a.H (levels a.H) a.r z).data.Bounded w
  trace : ∀ z : Reg 13,
    let e := j+(TicketSupply.supply a).val.length
    ∃ s t, Runs w program (start M h j u v a.H (levels a.H) a.r z) s t ∧
      s.data.mem = N ∧ step w program s = .halt e ∧ t+1 ≤ cost a

theorem finish (c : Cache) (M : Mem) (k : ℕ) (x : Bank) (d : Reg 13) :
    step w program (atRow c M k 67 x d) = .halt k := by
  have get : program[67]? = some (.halt 18) := by
    rw [program,List.getElem?_append_left (by rw [control_length]; decide),
      control,List.getElem?_mapIdx]
    rfl
  rw [step_halt (s := atRow c M k 67 x d) (p := program) (i := 18) get]
  exact congrArg Outcome.halt (Fin.append_left (x.data c M k).regs d (18 : Fin 19))

set_option maxHeartbeats 500000 in
theorem build (old : RowControl.Built w j u v M N a) : Filled w j u v M N a := by
  refine ⟨old.words,old.writes,?_,?_⟩
  · intro z hz
    refine ⟨?_,old.initial.2⟩
    intro i
    induction i using Fin.addCases with
    | left i =>
      unfold start atRow
      simp only [pair,Fin.append_left]
      exact old.initial.1 i
    | right i =>
      unfold start atRow
      simp only [pair,Fin.append_right]
      exact hz i
  intro z
  obtain ⟨y,t,go,le,_⟩ := old.trace
  obtain ⟨_,d,s,hs,tr⟩ := fuse go z
  refine ⟨_,s,tr,rfl,?_,by unfold cost; omega⟩
  exact finish _ _ _ _ _

theorem Filled.halt (a : Profile h b) (tr : Filled w j u v M N a) (z : Reg 13) :
    ∃ t ≤ cost a, run w program (cost a) (start M h j u v a.H (levels a.H) a.r z) =
      some (j+(TicketSupply.supply a).val.length,t) := by
  obtain ⟨_,s,go,_,endrun,le⟩ := tr.trace z
  exact ⟨s+1,le,run_mono (Executes.of_runs go (Executes.halt endrun)).run_eq le⟩

theorem execute (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M)
    (fz : Fits w (v+a.H)) (hz : u ≤ v) (rows : ProfileParse.Rows M u v a)
    (sep : j+(TicketSupply.supply a).val.length ≤ u) :
    ∃ N, Filled w j u v M N a := by
  obtain ⟨N,old⟩ := RowControl.fill hw hm fz hz rows sep
  exact ⟨N,build old⟩

end DFVS.Flat.FuseStep
