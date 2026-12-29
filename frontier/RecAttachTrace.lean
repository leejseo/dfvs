import RecAttachSetup
import TicketFinish

/-! # Installing restoration and ticket control under a saved caller -/
namespace DFVS.Flat.RecAttach
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open RecRAM (upper K bits digits Image Entry response)
open WorkMemory (pair)
open Indexed (Mask oracleFree)

variable {q b k j f n c site pc : ℕ} {B C D T N : Mem}
  {x : Data 48} {y z : Data 345} {a : Segment 64} {G : Segment 296}
  {Q : Program .standard 345} {V : Type} {key : V → ℕ} {d : Indexed.Data V} {W : Mask V}

open Relocate (left data state)
abbrev Saved := Fin 49 → ℕ

def registers (y : Data 345) : Saved := fun i => y.regs (Fin.natAdd 296 i)
def first (y : Data 345) : Data 296 := ⟨fun i => y.regs (Fin.castAdd 49 i),y.mem⟩

theorem split (y : Data 345) : data (left 296 (registers y)) (first y) = y := by
  refine Data.ext ?_ rfl
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp only [data,left,Fin.append_left,first]
  · intro j; simp only [data,left,Fin.append_right,registers]

def mapped (pc : ℕ) (P : TicketPatch.Code) : Program .standard 345 :=
  P.map (Relocate.instr (Fin.castAdd 49) pc (fun i => .halt (Fin.castAdd 49 i)))

def body (A : Segment 296) : Segment 345 where
  size := A.size
  code pc := mapped pc (A.code 0)
  length pc := by rw [mapped,List.length_map,A.length]

theorem body_good (h : G.Good) : (body G).Good := by
  intro pc
  change Fixed (mapped pc (G.code 0))
  constructor
  · intro i hi
    obtain ⟨o,mem,rfl⟩ := List.mem_map.mp hi
    have h := (h 0).1 _ mem
    cases o <;> exact h
  rintro ⟨i,hi,read⟩
  obtain ⟨o,mem,rfl⟩ := List.mem_map.mp hi
  apply (h 0).2
  refine ⟨o,mem,?_⟩
  cases o with
  | op k => cases k <;> exact read
  | _ => exact read

variable {A : Segment 296} {u : Data 296}

theorem body_run (go : Runs (bits q b) (A.code 0) ⟨0,first y⟩ ⟨A.size,u⟩ n) :
    (body A).RunsTo (bits q b) y (data (left 296 (registers y)) u) n := by
  intro Q pc place
  have r := Relocate.lift_run (Q:=Q) (b:=pc) (left 296 (registers y))
    (exit := fun i => .halt (Fin.castAdd 49 i)) (fun _ _ e => place e) go
  change Runs _ _ ⟨pc,data (left 296 (registers y)) (first y)⟩ _ _ at r
  rw [split] at r
  exact r

def move : Segment 345 := Segment.assignments [.copy (upper 41) 47]

def forward (y : Data 345) (u : Data 296) :=
  (data (left 296 (registers y)) u).set (upper 41) (u.regs 47)

theorem return_run (q b : ℕ) (y : Data 345) (u : Data 296) :
    move.RunsTo (bits q b) (data (left 296 (registers y)) u) (forward y u) 1 := by
  have h : Arg.Safe (bits q b) (data (left 296 (registers y)) u) [.copy (upper 41) 47] :=
    ⟨trivial,trivial⟩
  have e := (left 296 (registers y)).get u.regs 47
  unfold forward
  rw [← e]
  exact Segment.assign h

private theorem keep (y : Data 345) (u : Data 296) (i : Fin 49) :
    (data (left 296 (registers y)) u).regs (Fin.natAdd 296 i) =
      y.regs (Fin.natAdd 296 i) := by simp only [data,left,Fin.append_right,registers]

theorem finish {ans : Option (Mask V)} {E : Mem} (im : Image q b x B D y)
    (h : u.regs 47 = ans.isSome.toNat)
    (mem : u.mem = TicketPatch.joint q (K b) N C E)
    (wc : Words (width q) C) (we : Words (digits q b) E) :
    Image q b (response x N ans) C E (forward y u) := by
  refine ⟨?_,?_,mem,wc,we⟩
  · intro i
    simp only [response,forward,Data.set_regs,h]
    by_cases e : i = 41
    · rw [e,Function.update_self,Function.update_self]
    have ne : upper i ≠ upper 41 := fun t => e (Fin.ext (Nat.add_left_cancel (congrArg Fin.val t)))
    rw [Function.update_of_ne e,Function.update_of_ne ne]
    exact (keep y u (Fin.castAdd 1 i)).trans (im.regs i)
  · exact (keep y u 48).trans im.root

def restored (a : Segment 64) (site : ℕ) (G : Segment 296) : Segment 296 :=
  TicketBack.block a site (G.seq TicketPatch.clear)

def worker (a : Segment 64) (site : ℕ) (G : Segment 296) : Segment 345 :=
  init.seq ((body (restored a site G)).seq move)

theorem worker_good (h : a.Good) (hg : G.Good) : (worker a site G).Good :=
  init_good.seq ((body_good (TicketBack.block_good h (hg.seq TicketPatch.clear_good))).seq
    (Segment.assignments_good _))

theorem worker_size (a : Segment 64) (site : ℕ) (G : Segment 296) :
    (worker a site G).size = 2*a.size + 1577 + G.size := by
  change init.size + ((TicketBack.block a site (G.seq TicketPatch.clear)).size + 1) = _
  rw [init_size,TicketBack.block_size]
  change 72+(2*a.size+1376+(G.size+128)+1) = _
  omega

variable [Fintype V] [DecidableEq V]

theorem enter (h : Back.Solves a site)
    (im : Image q b x B D y) (hk : k ≤ b)
    (e : Back.Input (small y x.mem B q) q k d.vs.length d.es.length (K b))
    (fit : (small y x.mem B q).Bounded (width q+1))
    (ex : Budgets.Execution q x.mem N key d W k) (G : Segment 296) :
    ∃ u C E n, TicketBack.Journey key q (K b) ((restored a site G).code 0)
        (G.seq TicketPatch.clear) ⟨0,first y⟩ ⟨(restored a site G).size,u⟩ n ∧
      n ≤ 2050*Budgets.charge d W k ∧
      Image q b (response x N (d.restore oracleFree W k).val) C E (forward y u) := by
  obtain ⟨z,C,t,tr,mem,wc,flag,le⟩ := h.2 (by unfold K; omega) ex e rfl im.graph
  have p : ∀ i : Fin 64, (first y).regs (Fin.castAdd 232 i) = (small y x.mem B q).regs i :=
    fun _ => rfl
  have eq : (first y).mem = pair (TicketPatch.localWidth q (K b)+1)
      (small y x.mem B q).mem D := im.mem
  obtain ⟨u,E,n,go,pr,hu,we,lt⟩ :=
    TicketBack.execute tr h.1 fit p eq im.digit (At.whole ((restored a site G).code 0))
  rw [Nat.zero_add] at go
  rw [mem] at hu
  have pos : 0 < Budgets.charge d W k := by unfold Budgets.charge Restoration.charge; omega
  exact ⟨_,_,_,_,go,by omega,finish im ((pr 47).trans flag) hu wc we⟩

theorem callback (h : Back.Solves a site) (work : TicketBack.Implements G q (K b) c) :
    RecRAM.Callback (worker a site G) q b (2123*(c+128)) := by
  intro V ty eq key d j f k x N B D W y hk hb e _ ex _ _ _ im bounded
  obtain ⟨v,go,iv,i,fit⟩ := start im ex.volume hk hb e
  have ok : v.Bounded (bits q b) := (go (At.whole (init.code 0))).bounded bounded
  obtain ⟨u,C,E,n,tr,le,out⟩ := enter h iv hk i fit ex G
  have small : (first v).Bounded (bits q b) := ⟨fun _ => ok.1 _,ok.2⟩
  obtain ⟨m,lt,path⟩ := tr.runs work small
  refine ⟨_,C,E,_,go.seq ((body_run (A:=restored a site G) path).seq
    (return_run q b v u)),?_,out⟩
  have pos : 0 < Budgets.charge d W k := by unfold Budgets.charge Restoration.charge; omega
  have up := lt.trans (Nat.mul_le_mul_left (c+128) le)
  rw [Nat.mul_assoc]
  rw [Nat.mul_left_comm (c+128) 2050] at up
  have := Nat.le_mul_of_pos_left (Budgets.charge d W k) (by omega : 0 < c+128)
  omega

end DFVS.Flat.RecAttach
