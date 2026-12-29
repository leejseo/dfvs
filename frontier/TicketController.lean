import TicketWalk

/-! # Executing the complete nested walk from the two initialized outer rows -/
namespace DFVS.Flat.TicketCore
open Cslib.WordRAM Relocate
open Induce (Mem)
open Slots (Words WritesIn)
open TicketDigits (outerDigits)
open RamTicket (Outer parser wordBits group ticket schedule outer)
open private fits from TicketLoop

variable {w h b i : ℕ} {M N : Mem}

def clock (h b : ℕ) :=
  Mixed.ticks (outerDigits h b).maxima + ((RamTicket.outer h b).order.map fee).sum + 2

def start (M : Mem) (h b i : ℕ) (z : Reg 76) (r : Reg 7) :=
  outsideEntry h b i (Mixed.entry M i (i+2) 2) z r

structure Traversal (w h b i : ℕ) (M N : Mem) : Prop where
  words : Words w N
  frame : WritesIn M N i (ParsedLoop.limit i h b)
  trace :
    let R := (outerDigits h b).maxima
    ∃ P Q, OuterInit.Initialized w i h b M P ∧ Copy.Copied w P Q i (i+2) R ∧
      ∀ z r, ∃ s t, Walk w i h b (start Q h b i z r) s (schedule h b) t ∧
        s.data.mem = N ∧ step w program s = .halt 1 ∧ t+1 ≤ clock h b

theorem execute (hw : wordBits h b ≤ w) (hf : Fits w (ParsedLoop.limit i h b+1))
    (hm : Words w M) : ∃ N, Traversal w h b i M N := by
  have bound : i+4 ≤ ParsedLoop.limit i h b := by
    unfold ParsedLoop.limit TicketLoop.top TicketLoop.data
    omega
  have ho := hf.of_le (show 1 ≤ ParsedLoop.limit i h b + 1 by omega)
  have len : (outerDigits h b).maxima.length = 2 := rfl
  have he : i+2+(outerDigits h b).maxima.length = i+4 := by omega
  obtain ⟨N,t⟩ := MixedFeed.execute (i := i) (d := i+2) (act := Stage w i)
    hm ho (hf.of_le (by omega)) (by omega) (fits (outerDigits h b) hw)
    (he.le.trans bound) (fun _ x h hx => by rw [he]; exact stage hw hf h x hx)
    _ (outerDigits h b).order
  obtain ⟨P,feed,run⟩ := t.trace
  obtain ⟨Q,y,copy,_,walk,_⟩ := run.trace
  refine ⟨N,t.words,t.frame,P,Q,OuterInit.execute hw feed,copy,?_⟩
  intro z r
  rw [len] at walk
  obtain ⟨u,a,n,le,go⟩ := double walk z r
  obtain ⟨endrun,halt⟩ := finish (w := w) N i h b y u a
  have tr := go.seq (.pass endrun)
  rw [List.append_nil] at tr
  refine ⟨_,n+1,tr,rfl,halt,?_⟩
  unfold clock
  omega

end DFVS.Flat.TicketCore
