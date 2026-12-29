import ProfileMachine

/-! # The full preparation routine ending with both copies of the digits -/
namespace DFVS.Flat.ProfileCopy
open Cslib.WordRAM
open Relocate
open Induce (Mem)
open Slots (Words)
open RamTicket (Outer parser)

def main := widen ProfileMachine.program 2

def use (i : Fin 70) := decide (i = 54)

def args : Fin 6 → Arg 70 := ![.lit 0,.lit 1,.reg 68,.reg 54,.reg 69,.lit 0]

def program := chain main Copy.program use args

def start (M : Mem) (h b i j d u v : ℕ) :=
  add (add (ProfileMachine.start M h b i j u v) ![j,d]) (fun _ : Fin 6 => 0)

theorem length : program.length = 428 := by
  rw [program,chain_length,main,widen,List.length_map,ProfileMachine.length,Copy.fixed.1]

variable {w h b i j d u v k : ℕ} {M N P : Mem}
  {p : Profile h b} {x : Outer h b}

theorem arg_values (y : State 68) (j d n : ℕ) (M : Mem) (e : y.data.regs 54 = j+n) :
    ∀ i, (args i).read (add y ![j,d]).data.regs = (Copy.entry M j d n).data.regs i := by
  intro i
  fin_cases i <;> first | rfl | exact e

def cost (x : Outer h b) :=
  ProfileMachine.cost x +
  match (parser x).val with
  | none => 0
  | some p => 6+(6*(TicketSupply.supply p).val.length+2)

structure Prepared (w i j d u v : ℕ) (M N : Mem) (x : Outer h b) : Prop where
  words : Words w N
  initial : (start M h b i j d u v).data.Bounded w
  trace : ∃ s t, Runs w program (start M h b i j d u v) s t ∧ s.data.mem = N ∧
    step w program s = .halt (ProfileMachine.output d (parser x).val) ∧
    program[s.pc]? = some (.halt (if (parser x).val.isSome then 74 else 0)) ∧ t+1 ≤ cost x ∧
    ∀ p, (parser x).val = some p →
      s.data.regs 13 = p.H ∧ s.data.regs 27 = levels p.H ∧ s.data.regs 25 = p.r

theorem Prepared.halt (tr : Prepared w i j d u v M N x) :
    ∃ t ≤ cost x, run w program (cost x) (start M h b i j d u v) =
      some (ProfileMachine.output d (parser x).val,t) := by
  obtain ⟨_,s,go,_,endrun,_,le,_⟩ := tr.trace
  exact ⟨s+1,le,run_mono (Executes.of_runs go (Executes.halt endrun)).run_eq le⟩

theorem bounded (tr : ProfileMachine.Computed w i j u v M N x)
    (hj : Fits w j) (hd : Fits w d) : (start M h b i j d u v).data.Bounded w := by
  apply Relocate.bounded _ _ (fun _ => fits_zero _)
  apply Relocate.bounded (x := ProfileMachine.start M h b i j u v) tr.initial
  intro k
  fin_cases k
  · exact hj
  exact hd

theorem skip (tr : ProfileMachine.Computed w i j u v M N x)
    (hj : Fits w j) (hd : Fits w d) (bad : (parser x).val = none) :
    Prepared w i j d u v M N x := by
  obtain ⟨s,t,go,mem,done,pc,le,_⟩ := tr.trace
  rw [bad] at done pc
  have hpc : ProfileMachine.program[s.pc]? = some (.halt 0) := pc
  have stop : main[(add s ![j,d]).pc]? = some (.halt 0) :=
    widen_halt (P := ProfileMachine.program) (y := s) hpc _
  have e : s.data.regs 0 = 0 := by
    rw [step_halt hpc] at done
    exact Outcome.halt.inj done
  have left := chain_prefix Copy.program use args (widen_run go ![j,d]) (fun _ : Fin 6 => 0)
  have endpc : program[(add (add s ![j,d]) (fun _ : Fin 6 => 0)).pc]? = some (.halt 0) :=
    chain_dest Copy.program use args stop _
  refine ⟨tr.words,bounded tr hj hd,_,_,left,mem,?_,by rw [bad]; exact endpc,by rw [cost,bad]; exact le,by simp [bad]⟩
  rw [bad,step_halt endpc]
  exact congrArg Outcome.halt e

theorem accept (tr : ProfileMachine.Computed w i j u v M P x)
    (hit : (parser x).val = some p)
    (copy : Copy.Copied w P N j d (TicketSupply.supply p).val)
    (fj : Fits w (j+(TicketSupply.supply p).val.length))
    (fd : Fits w (d+(TicketSupply.supply p).val.length))
    (fo : Fits w 1) : Prepared w i j d u v M N x := by
  obtain ⟨s,t,go,mem,done,pc,le,live⟩ := tr.trace
  rw [hit] at done pc
  let n := (TicketSupply.supply p).val.length
  have hpc : ProfileMachine.program[s.pc]? = some (.halt 54) := pc
  have stop : main[(add s ![j,d]).pc]? = some (.halt 54) :=
    widen_halt (P := ProfileMachine.program) (y := s) hpc _
  have e : s.data.regs 54 = j+n := by
    rw [step_halt hpc] at done
    exact Outcome.halt.inj done
  let a : State 6 := ⟨0,(Copy.entry P j d n).data⟩
  have init : a.data.Bounded w := by
    refine ⟨?_,tr.words⟩
    intro l
    fin_cases l
    · exact fits_zero _
    · exact fo
    · exact fj.of_le (Nat.le_add_right _ _)
    · exact fj
    · exact fd.of_le (Nat.le_add_right _ _)
    · exact fits_zero _
  obtain ⟨z,run⟩ := copy.trace
  let y : State 6 := ⟨6,(Copy.Bank.mk N (j+n) (j+n) (d+n) z).data⟩
  have walk := chain_run (a := a) (d := y) use args (widen_run go ![j,d]) stop rfl
    (fun _ : Fin 6 => 0) rfl mem (arg_values s j d n P e) init run
  have halt : step w Copy.program y = .halt (d+n) :=
    step_halt (s := y) (i := 4) rfl
  have stop' := chain_stop use args (add s ![j,d]) main halt
  refine ⟨copy.fits tr.words fo,bounded tr (fj.of_le (Nat.le_add_right _ _))
    (fd.of_le (Nat.le_add_right _ _)),?_⟩
  rw [cost,hit]
  have endpc := chain_halt (Q := Copy.program) (j := 4) (d := y) use args (add s ![j,d]) main rfl
  refine ⟨_,t+1+6+(6*n+1),walk,rfl,stop',endpc,?_,fun p' e => live p' (hit.trans e)⟩
  change t+1+6+(6*n+1)+1 ≤ ProfileMachine.cost x + (6+(6*n+2))
  omega

def Post (j d : ℕ) (x : Outer h b) (N : Mem) : Prop :=
  ∀ p, (parser x).val = some p →
    Block.HoldsList j (TicketSupply.supply p).val N ∧
    Block.HoldsList d (TicketSupply.supply p).val N

theorem execute (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M)
    (hi : i+2 ≤ j) (hd : j+TicketLoop.cells h ≤ d)
    (hu : d+TicketLoop.cells h ≤ u) (hv : u+h ≤ v) (hf : Fits w (v+(h+b)+1))
    (held : Block.HoldsList i [x.1.val,x.2.val] M) :
    ∃ N, Prepared w i j d u v M N x ∧ Post j d x N ∧ Slots.WritesIn M N j (v+(h+b)) := by
  obtain ⟨P,tr,post,frame⟩ :=
    ProfileMachine.execute hw hm hi (by omega : j+TicketLoop.cells h ≤ u) hv hf held
  cases hit : (parser x).val with
  | none =>
    refine ⟨P,skip tr (hf.of_le (by omega)) (hf.of_le (by omega)) hit,?_,frame⟩
    intro p hp
    rw [hit] at hp
    contradiction
  | some p =>
    have len : (TicketSupply.supply p).val.length ≤ TicketLoop.cells h := by
      rw [TicketSupply.supply_val]
      exact TicketDigits.cells_le _
    obtain ⟨R,_,fr⟩ := post
    rw [hit] at fr
    change Induce.Writes R j (TicketSupply.supply p).val P at fr
    have fj := hf.of_le (show j+(TicketSupply.supply p).val.length ≤ v+(h+b)+1 by omega)
    have fd := hf.of_le (show d+(TicketSupply.supply p).val.length ≤ v+(h+b)+1 by omega)
    obtain ⟨N,cp⟩ := Copy.copy fr.held (.inl (by omega)) fj fd
    refine ⟨N,accept tr hit cp fj fd (hf.of_le (by omega)),?_,?_⟩
    · intro a ha
      rw [hit] at ha
      cases ha
      exact ⟨cp.source,cp.written.held⟩
    intro k hk
    exact (cp.written.away k (by omega)).trans (frame k hk)

end DFVS.Flat.ProfileCopy
