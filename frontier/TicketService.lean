import TicketInit

/-! # One segment for a trial's complete ticket controller -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
open WorkMemory (pair)

variable {V : Type} [Fintype V] [DecidableEq V] {q K h b w t k pc : ℕ} {T B C D E : Mem}
    {F : Reg} {v : Data 48} {y z : Data R}
    {A : Segment R} {Q : Code} {H : Indexed.Data V} {W : Mask V} {key : V → ℕ}

def projects (y : Data R) (v : Data 48) :=
  ∀ j : Fin 48, y.regs (Fin.castAdd 248 j) = v.regs j

def lower (q : ℕ) (T C : Mem) (z : Data R) : Data 48 :=
  ⟨fun j => z.regs (Fin.castAdd 248 j),pair (width q) T C⟩

omit [Fintype V] [DecidableEq V] in
theorem header (args : LinkTrial.Request v H q h b) (p : projects y v) :
    Header q h b H (front y) :=
  ⟨(p 31).trans args.arcs,(p 32).trans args.budget,(p 33).trans args.count,
    (p 34).trans args.address,(p 35).trans args.zero,(p 21).trans args.cap,
    (p 22).trans args.verts,(p 25).trans args.bits⟩

omit [Fintype V] [DecidableEq V] in
theorem returns {x : Option (Mask V)} (args : LinkTrial.Request v H q h b)
    (p : projects y v) (flag : z.regs 31 = LinkTrial.bit x)
    (keep : ∀ r : Fin R, ∀ hr : r.val < 64, r ≠ 31 → z.regs r = front y ⟨r.val,hr⟩) :
    LinkTrial.Responds q T C x v (lower q T C z) := by
  have e (j : Fin 48) (hj : j.val ≠ 31) : (lower q T C z).regs j = v.regs j :=
    (keep (Fin.castAdd 248 j) (by change j.val < 64; omega)
      (fun a => hj (congrArg Fin.val a))).trans (p j)
  refine ⟨rfl,flag,(e 34 (by decide)).trans args.address,
    (e 35 (by decide)).trans args.zero,?_⟩
  intro j hj
  apply e
  unfold LinkTrial.saved at hj
  omega

def charge (H : Indexed.Data V) (W : Mask V) (b : ℕ) :=
  let h := (H.card W).val
  253+11*(TicketMachine.cost h b-1)+TicketSearch.bill H W none (RamTicket.schedule h b)

theorem time (H : Indexed.Data V) (W : Mask V) (b : ℕ) :
    charge H W b ≤ 25*TicketMachine.charge H W b := by
  have ha : 18 ≤ TicketMachine.cost (H.card W).val b := by
    unfold TicketMachine.cost TicketCore.clock
    omega
  simp only [charge,TicketMachine.charge]
  omega

theorem charge_le (hd : H.Valid) (W : Mask V) (b : ℕ) :
    charge H W b ≤ 825*(H.disjoint W b).time :=
  (time H W b).trans ((Nat.mul_le_mul_left 25 (TicketMachine.charge_le hd W b)).trans
    (by rw [← Nat.mul_assoc]))

structure Replied (q K : ℕ) (T C : Mem) (v : Data 48) (y z : Data R)
    (x : Option (Mask V)) (D : Mem) : Prop where
  mem : z.mem = joint q K T C D
  reply : LinkTrial.Responds q T C x v (lower q T C z)
  saved : ∀ j : Fin R, j.val < 64 → j ≠ 31 → z.regs j = y.regs j

structure Verified (w t q K b : ℕ) (key : V → ℕ) (H : Indexed.Data V) (W : Mask V)
    (T C : Mem) (v : Data 48) (y : Data R) (Q : Code) (pc : ℕ) (A : Segment R)
    (P : Witness (H.card W).val b) : Prop where
  trace : ∃ z E n, Trip w q K (H.card W).val b key H W T (front y) Q A P
    ⟨pc,y⟩ ⟨pc+(block A).size,z⟩ n ∧ Replied q K T C v y z (H.disjoint W b).val E ∧
    Words t E ∧ n ≤ charge H W b

abbrev Completed (w t q K b : ℕ) (key : V → ℕ) (H : Indexed.Data V) (W : Mask V)
    (T C : Mem) (v : Data 48) (y : Data R) (Q : Code) (pc : ℕ) (A : Segment R) :=
  Verified w t q K b key H W T C v y Q pc A Unrestricted

variable {P : Witness (H.card W).val b}

theorem complete (args : LinkTrial.Request v H q (H.card W).val b)
    (low : v.mem = pair (width q) T B)
    (ch : TicketLoop.Chain (Strong key q H W P) (B,none)
      (RamTicket.schedule (H.card W).val b) (C,(H.disjoint W b).val))
    (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width (H.card W).val b ≤ t)
    (regK : y.regs 64 = K) (p : projects y v) (mem : y.mem = pair (localWidth q K+1) v.mem D) (hd : Words t D)
    (here : At Q pc ((block A).code pc)) :
    Verified w t q K b key H W T C v y Q pc A P := by
  have head := header args p
  rw [low] at mem
  obtain ⟨z,init,win⟩ := launch room hw head regK mem
  obtain ⟨pre,post⟩ := Segment.split here
  obtain ⟨J,sched⟩ := TicketMachine.execute hw hd ch
  obtain ⟨s,n,tr,hs,stop,le⟩ := sched.trace
  obtain ⟨r,m,go,endMem,flag,keep,lt⟩ := run tr (placed post) room hw head win sched.initial stop
  rw [hs] at endMem
  have saved (j : Fin R) (hj : j.val < 64) (ne : j ≠ 31) : r.regs j = y.regs j :=
    keep j hj ne
  have link := (Trip.run (init pre)).seq go
  rw [Nat.add_assoc] at link
  refine ⟨r,J,_,link,⟨endMem,returns args p flag keep,saved⟩,sched.words,?_⟩
  simp only [charge]
  simp only at lt
  omega

theorem Verified.runs (saved : Verified w t q K b key H W T C v y Q pc A P)
    (hk : 1 ≤ k) (worker : Contract A w q K (H.card W).val b key H W T (front y) k P) :
    ∃ z E n, Runs w Q ⟨pc,y⟩ ⟨pc+(block A).size,z⟩ n ∧
      Replied q K T C v y z (H.disjoint W b).val E ∧ Words t E ∧ n ≤ k*charge H W b := by
  obtain ⟨z,E,m,go,ans,fit,le⟩ := saved.trace
  obtain ⟨n,hn,proof⟩ := go.runs hk worker
  exact ⟨z,E,n,proof,ans,fit,hn.trans (Nat.mul_le_mul_left k le)⟩

theorem plain {a c : TicketLink.Worker V} {L : List (Branch h b)}
    (ch : TicketLoop.Chain (TicketLink.Step q key H W) a L c) :
    TicketLoop.Chain (Strong key q H W Unrestricted) a L c := by
  induction ch with
  | nil => exact .nil
  | cons step _ ih => exact .cons ⟨step,fun _ => trivial⟩ ih

theorem execute (srv : LinkTrial.Service q key H W b T B C v)
    (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width (H.card W).val b ≤ t)
    (regK : y.regs 64 = K) (p : projects y v) (mem : y.mem = pair (localWidth q K+1) v.mem D)
    (hd : Words t D) (here : At Q pc ((block A).code pc)) :
    Completed w t q K b key H W T C v y Q pc A :=
  complete srv.args srv.mem (plain (TicketLink.scheduled srv.work)) room hw regK p mem hd here

theorem Completed.runs (saved : Completed w t q K b key H W T C v y Q pc A)
    (hk : 1 ≤ k) (worker : Serves A w q K (H.card W).val b key H W T (front y) k) :
    ∃ z E n, Runs w Q ⟨pc,y⟩ ⟨pc+(block A).size,z⟩ n ∧
      Replied q K T C v y z (H.disjoint W b).val E ∧ Words t E ∧ n ≤ k*charge H W b :=
  Verified.runs saved hk worker

theorem uniform (srv : LinkTrial.Service q key H W b T B C v)
    (hk : (H.card W).val + b ≤ K) (regK : y.regs 64 = K)
    (p : projects y v) (mem : y.mem = pair (localWidth q K+1) v.mem D)
    (hd : Words (localWidth q K) D) (here : At Q pc ((block A).code pc)) :
    Completed (localWidth q K+2) (localWidth q K) q K b key H W T C v y Q pc A := by
  refine execute srv ?_ ?_ regK p mem hd here
  · exact space q K (localWidth q K) |>.trans (by
      unfold bits
      exact Nat.pow_le_pow_right Nat.two_pos (by omega))
  · unfold localWidth TicketLoop.width RamTicket.wordBits; omega

end DFVS.Flat.TicketPatch
