import RecClean

/-! # Physical placements for a 48-register controller and a restoration worker -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open TicketPatch (joint)
variable {w q b i j u n c : ℕ} {B D : Mem}
  {x z : Data 48} {s t : State 48} {y v : Data 345}
  {Q : Program .standard 345} {worker : Segment 345}

variable {pc : ℕ}
set_option maxRecDepth 6000

def rewriteRegs (y : Data 345) (x : Fin 48 → ℕ) (r : Fin 345) :=
  if h : 296 ≤ r.val ∧ r.val < 344 then x ⟨r.val-296,by omega⟩ else y.regs r

def embed (y : Data 345) : Relocate.Emb 48 345 where
  idx := upper
  pack := rewriteRegs y
  get x i := by
    unfold rewriteRegs upper
    rw [dif_pos (by simp; omega)]
    congr 1; ext; simp
  set x i v := by
    funext r
    unfold rewriteRegs upper
    by_cases e : r.val = 296+i.val
    · have he : r = upper i := Fin.ext e
      subst r
      simp [upper,show 296+i.val < 344 by omega]
    rw [Function.update_of_ne (fun a => e (congrArg Fin.val a))]
    split
    · exact (Function.update_of_ne (fun a => e (by have := congrArg Fin.val a; simp only at this; omega)) _ _).symm
    rfl

theorem project (h : ∀ i, y.regs (upper i) = x.regs i) (mem : y.mem = x.mem) :
    Relocate.data (embed y) x = y := by
  refine Data.ext ?_ mem.symm
  funext j
  change rewriteRegs y x.regs j = _
  unfold rewriteRegs
  split
  · rw [← h]; congr 1; ext; simp [upper]; omega
  rfl

theorem base_reg (y : Data 345) (x : Data 48) :
    (Relocate.data (embed y) x).regs 344 = y.regs 344 := rfl

def exit (pc : ℕ) (r : Fin 48) : Relocate.Cmd 345 :=
  if r = 0 then .jump (pc+8603) else .halt (upper r)

def body (pc : ℕ) := inner.map (Relocate.instr upper pc (exit pc))

def block (pc : ℕ) (worker : Segment 345) : Program .standard 345 :=
  body pc ++ (worker.code (pc+8603) ++ [.jump (pc+8601)])

theorem inner_size : inner.length = 8603 := by
  rw [inner,Segment.close,List.length_append,Segment.length]; rfl

theorem body_size : (body pc).length = 8603 := by rw [body,List.length_map,inner_size]

theorem mapped {P : Program .standard 48} (h : Fixed P) (pc : ℕ) :
    Fixed (P.map (Relocate.instr upper pc (exit pc))) := by
  constructor
  · intro i hi
    obtain ⟨o,mem,rfl⟩ := List.mem_map.mp hi
    have := h.1 _ mem
    cases o with
    | halt r => simp only [Relocate.instr,exit]; split <;> trivial
    | _ => exact this
  rintro ⟨i,hi,read⟩
  obtain ⟨o,mem,rfl⟩ := List.mem_map.mp hi
  apply h.2
  refine ⟨o,mem,?_⟩
  cases o with
  | op k => cases k <;> exact read
  | halt r => simp only [Relocate.instr,exit] at read; split at read <;> exact read
  | _ => exact read

theorem block_good (h : worker.Good) (pc : ℕ) : Fixed (block pc worker) := by
  refine (mapped inner_fixed pc).append ((h _).append ?_)
  simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

structure Placed (Q : Program .standard 345) (pc : ℕ) (worker : Segment 345) : Prop where
  head : At Q pc (body pc)
  call : Q[pc+8600]? = some (.jump (pc+8603))
  service : At Q (pc+8603) (worker.code (pc+8603))
  back : Q[pc+8603+worker.size]? = some (.jump (pc+8601))
  last : Q[pc+8602]? = some (.halt (upper 41))

private theorem start_end (a : Segment 48) :
    At (a.close 41) 0 (a.code 0) ∧ (a.close 41)[a.size]? = some (.halt 41) := by
  have h : At (a.close 41) 0 (a.code 0 ++ [.halt 41]) := At.whole _
  have k := h.right.single
  rw [Nat.zero_add,a.length] at k
  exact ⟨h.left,k⟩

theorem inner_sites : Sites inner 0 hole :=
  sites (start_end (controller hole)).1

theorem place (h : At Q pc (block pc worker)) : Placed Q pc worker := by
  change At Q pc (body pc ++ _) at h
  have a := h.left
  have b := h.right
  rw [body_size] at b
  have back := b.right.single
  rw [Segment.length] at back
  have c : inner[8600]? = some (.halt 0) := inner_sites.call.single
  have last := (start_end (controller hole)).2
  change inner[8602]? = some (.halt 41) at last
  exact ⟨a,a (by rw [body,List.getElem?_map,c]; rfl),b.left,back,
    a (by rw [body,List.getElem?_map,last]; rfl)⟩

theorem bits_le (q b : ℕ) : width q+2 ≤ bits q b := by
  unfold bits digits TicketPatch.localWidth
  omega

theorem Placed.lift (site : Placed Q pc worker) (h : Image q b s.data B D y)
    (clean : Clean q s.pc s.data) (go : Runs (width q) inner s t n) :
    ∃ v, Runs (bits q b) Q ⟨pc+s.pc,y⟩ ⟨pc+t.pc,v⟩ n ∧
      Clean q t.pc t.data ∧ Image q b t.data B D v := by
  obtain ⟨c,run⟩ := tidy (b := b) (B := B) (D := D) clean go
  have wide := Runs.mono_width inner_fixed.2 run ((Nat.le_add_right _ 2).trans (bits_le q b))
  have tr := Relocate.lift_run (Q := Q) (b := pc) (exit := exit pc) (embed y)
    (fun _ _ e => site.head e) wide
  let z := Relocate.data (embed y) (extend q b B D t.data)
  have e : Relocate.data (embed y) (extend q b B D s.data) = y := project h.regs h.mem
  change Runs _ _ ⟨pc+s.pc,Relocate.data (embed y) (extend q b B D s.data)⟩ ⟨pc+t.pc,z⟩ _ at tr
  rw [e] at tr
  exact ⟨z,tr,c,fun i => (embed y).get t.data.regs i,h.root,rfl,h.graph,h.digit⟩

end DFVS.Flat.RecRAM
