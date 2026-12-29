import TicketWorker

/-! # The linked double countdown in schedule order -/
namespace DFVS.Flat.TicketCore
open Cslib.WordRAM Relocate
open Induce (Mem)
open Slots (Words WritesIn)
open TicketLoop (top)
open TicketDigits (outerDigits)
open RamTicket (Outer parser wordBits group ticket schedule outer)

variable {w h b i j k e t : ℕ} {s z : State 7}
  {M N : Mem} {x : Outer h b} {p : Profile h b}

def fee (x : Outer h b) := 78+ProfileCopy.cost x +
  match (parser x).val with
  | none => 0
  | some p => 7 + (Mixed.ticks (TicketSupply.supply p).val + 2)

theorem single (act : Stage w i M N x) (j k : ℕ) (z : Reg 76) (r : Reg 7) :
    ∃ y a t, t ≤ 1+fee x ∧
      Walk w i h b (outside (saved h b i) z r (home M i j k 0))
        (outside (saved h b i) y a (home N i (i+2+2) k 1)) (group x) t := by
  cases act with
  | skip bad run =>
    obtain ⟨y,n,le,go,_⟩ := prepare run j k z r
    rw [onExit,bad] at go
    rw [fee,group,← RamTicket.parser_val,bad]
    refine ⟨y,r,n+2,?_,.pass (go.trans (return_outer N h b i j k y r))⟩
    change n+2 ≤ 1+(78+ProfileCopy.cost x+0)
    omega
  | @visit _ _ _ p hit run held rows tr =>
    obtain ⟨y,n,le,go,he⟩ := prepare run j k z r
    obtain ⟨a,init,loop⟩ := tr
    rw [onExit,hit] at go
    let K := (TicketSupply.supply p).val
    let U := Fin.append (frame h b i j k) y
    let d := TicketLoop.data i h
    have setup := open_counter _ h b i j k K.length y r (he p hit).1 init
    have lim : d+K.length ≤ top i h := by
      unfold K
      rw [TicketSupply.supply_val]
      exact Nat.add_le_add_left (TicketDigits.cells_le p) _
    obtain ⟨_,_,work⟩ := inner_walk U hit loop held rows lim
      (he p hit).2.1 (he p hit).2.2.1 (he p hit).2.2.2 rfl rfl
    have close := close_counter (w := w) (d := d) (e := d+K.length) (δ := d-(i+4)) U N a
    let endregs := (Mixed.regs N d (d+K.length) (d-(i+4)) d a).regs
    have endrun := close.trans (return_outer N h b i j k y endregs)
    rw [fee,group,← RamTicket.parser_val,hit]
    refine ⟨y,endregs,n+7+Mixed.ticks K+(2+2),?_,?_⟩
    · change n+7+Mixed.ticks K+(2+2) ≤ 1+(78+ProfileCopy.cost x+(7+(Mixed.ticks K+2)))
      omega
    have both := (Walk.pass (go.trans setup)).seq work
    have finish := both.seq (.pass endrun)
    rw [List.append_nil] at finish
    exact finish

def outsideEntry (h b i : ℕ) (s : State 7) (z : Reg 76) (y : Reg 7) :=
  outside (saved h b i) z y s

theorem double {K : List (Outer h b)}
    (tr : Mixed.Trace w (i+2) (i+2+2) (i+2-i) (outerDigits h b).encode
      (Stage w i) s z K t) (u : Reg 76) (r : Reg 7) :
    ∃ y a n, n ≤ t+(K.map fee).sum ∧
      Walk w i h b (outsideEntry h b i s u r) (outsideEntry h b i z y a) (K.flatMap group) n := by
  induction tr generalizing u r with
  | @visit M N j x a _ _ call _ _ =>
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact single call j x u r
  | dec _ _ go =>
    exact ⟨u,r,7,le_rfl,.pass (outer_run _ _ _ rfl go (.inl le_rfl))⟩
  | roll _ hi go =>
    exact ⟨u,r,8,le_rfl,.pass (outer_run _ _ _ rfl go (.inr ⟨rfl,hi.ne⟩))⟩
  | seq _ _ a b =>
    obtain ⟨v,e,t,ht,go⟩ := a u r
    obtain ⟨y,d,l,hl,stop⟩ := b v e
    rw [List.map_append,List.sum_append,List.flatMap_append]
    exact ⟨y,d,t+l,by omega,go.seq stop⟩

theorem finish (M : Mem) (i h b k : ℕ) (y : Reg 76) (r : Reg 7) :
    let a := outsideEntry h b i (home M i (i+2) k 1) y r
    let z := outsideEntry h b i (home M i (i+2) k 12) y r
    Runs w quiet a z 1 ∧ step w program z = .halt 1 := by
  have tr := outer_run (saved h b i) y r (w := w)
    (s := home M i (i+2) k 1) (z := home M i (i+2) k 12) rfl (.single Mixed.finish.1)
    (.inl (by decide))
  exact ⟨tr,step_halt (s := outsideEntry h b i (home M i (i+2) k 12) y r)
    (i := headIdx 1) ((blocks true).1 12 _ rfl)⟩

end DFVS.Flat.TicketCore
