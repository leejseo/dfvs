import RadixRun

/-!
# Producing the commands for the scalar radix processor

The indexed command builder reads the cached profile data and the
same key lists as TicketSupply. It never computes the binomial,
minimum or period of a slot to fill a command. Those calculations
are performed by the instructions in RadixStep.
-/
namespace DFVS.Flat.RadixList
open RamTicket Indexed RadixStep
open Finset
variable {h b : ℕ}

abbrev Builder := List Request → Code (List Request)

def pair (u v : Builder) : Builder := fun tail => do
  let L ← v tail
  u L

def cells {A : Type} (u : A → Builder) : List A → Builder
  | [] => fun tail => .ret tail
  | x::xs => pair (u x) (cells u xs)

def table {A : Type} (u : A → Builder) (keys : Code (List A)) : Builder := fun tail => do
  let L ← keys
  cells u L tail

def cost (L : List Request) := (L.map Request.cost).sum

theorem cost_append (L R : List Request) : cost (L++R) = cost L + cost R := by
  simp [cost]

structure Covers (h b : ℕ) (u : Builder) (v : TicketSupply.Writer) : Prop where
  suffix : ∀ L, (u L).val = (u []).val ++ L
  valid : ∀ r ∈ (u []).val, r.Valid h b
  val : ∀ R, (v R).val = (u []).val.map Request.maximum ++ R
  time : ∀ L R, (u L).time + cost (u []).val ≤ 8*(v R).time

variable {u z : Builder} {v t : TicketSupply.Writer}

theorem combine (hu : Covers h b u v) (hz : Covers h b z t) :
    Covers h b (pair u z) (TicketSupply.pair v t) := by
  have eq : (pair u z []).val = (u []).val ++ (z []).val := by
    rw [pair,Code.val_bind,hu.suffix]
  constructor
  · intro L
    rw [eq,pair,Code.val_bind,hu.suffix,hz.suffix L,List.append_assoc]
  · intro r hr
    rw [eq] at hr
    exact (List.mem_append.mp hr).elim (hu.valid _) (hz.valid _)
  · intro R
    rw [eq,TicketSupply.pair,Code.val_bind,hu.val,hz.val,List.map_append,List.append_assoc]
  · intro L R
    rw [eq,pair,Code.time_bind,TicketSupply.pair,Code.time_bind,cost_append]
    have := hu.time (z L).val (t R).val
    have := hz.time L R
    omega

theorem onCells {A : Type} {f : A → Builder} {g : A → TicketSupply.Writer}
    (hf : ∀ x, Covers h b (f x) (g x)) (L : List A) :
    Covers h b (cells f L) (TicketSupply.cells g L) := by
  induction L with
  | nil =>
    exact ⟨fun _ => rfl,(fun _ h => nomatch h),fun _ => rfl,fun _ _ =>
      (by decide : 1+0 ≤ 8*1)⟩
  | cons x L ih => exact combine (hf x) ih

theorem onTable {A : Type} {f : A → Builder} {g : A → TicketSupply.Writer}
    (hf : ∀ x, Covers h b (f x) (g x)) (keys : Code (List A)) :
    Covers h b (table f keys) (TicketSupply.table g keys) := by
  have h₀ := onCells hf keys.val
  refine ⟨h₀.suffix,h₀.valid,h₀.val,?_⟩
  intro L R
  simp only [table,TicketSupply.table,Code.time_bind,Code.val_bind]
  have := h₀.time L R
  omega

variable {p : Profile h b} (d : RamTicket.Meta p)

def mask (i : ℕ) : Builder := fun tail => do
  let n ← d.cnt i
  let k ← d.cnt (i+1)
  return Request.pick n k :: tail

def cut (j : ℕ) : Builder := fun tail => do
  let z ← d.del j
  return Request.cut z :: tail

def option (i a : ℕ) : Builder := fun tail =>
  if a = 1 then .ret (.pick 0 0 :: tail) else do
    let k ← d.budget i a
    let s ← d.width i a
    return Request.options k s :: tail

def slot (i : ℕ) : Builder := fun tail => .ret (.slot i :: tail)

theorem mask_spec (i : ℕ) :
    Covers h b (mask d i) (TicketSupply.digit (d.maskRadix i)) := by
  constructor
  · exact fun _ => rfl
  · intro r hr
    simp only [mask,Code.val_bind,Meta.cnt_val,Code.val_pure,List.mem_singleton] at hr
    subst r
    exact ⟨mask_size p _,anchor_antitone _ _ _ (Nat.le_succ _)⟩
  · intro R
    simp only [mask,Code.val_bind,Meta.cnt_val,Code.val_pure,TicketSupply.digit,Code.val_step,
      Code.val_ret,Meta.maskRadix_val]
    rfl
  · intro L R
    simp only [mask,TicketSupply.digit,Code.time_bind,Code.time_step,Code.time_ret,Code.time_pure,
      Code.val_bind,Code.val_pure,Meta.maskRadix,chooseAt_time,cost,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Request.cost]
    omega

theorem cut_spec (j : ↥(Icc 1 p.H)) :
    Covers h b (cut d j) (TicketSupply.digit (d.cutRadix j)) := by
  constructor
  · exact fun _ => rfl
  · intro r hr
    simp only [cut,Code.val_bind,Meta.del_val,Code.val_pure,List.mem_singleton] at hr
    subst r
    exact width_bound p j
  · intro R
    simp only [cut,Code.val_bind,Meta.del_val,Code.val_pure,TicketSupply.digit,Code.val_step,
      Code.val_ret,Meta.cutRadix_val]
    rfl
  · intro L R
    simp only [cut,TicketSupply.digit,Code.time_bind,Code.time_step,Code.time_ret,Code.time_pure,
      Code.val_bind,Code.val_pure,Meta.cutRadix,cost,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Request.cost]
    omega

theorem option_spec (i : ℕ) (a : ↥(starts p.H p.r (i+1))) :
    Covers h b (option d i a) (TicketSupply.digit (d.optionRadix i a)) := by
  unfold option
  by_cases he : a.val = 1
  · simp only [Meta.optionRadix,if_pos he]
    refine ⟨fun _ => rfl,?_,fun _ => rfl,?_⟩
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨Nat.zero_le _,le_rfl⟩
    exact fun _ _ => (by decide : 1+(8+0) ≤ 8*(1+(1+1)+1))
  simp only [Meta.optionRadix,if_neg he]
  constructor
  · exact fun _ => rfl
  · intro r hr
    simp only [Code.val_bind,Meta.budget_val,Meta.width_val,Code.val_pure,List.mem_singleton] at hr
    subst r
    exact ⟨budget_bound p i a,size_bound p i a⟩
  · intro R
    simp only [Code.val_bind,Code.val_pure,TicketSupply.digit,Code.val_step,
      Code.val_ret,chooseAt_val,power_eq]
    simp only [Request.maximum,Request.radix,cap,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,pow_mul]
    rfl
  · intro L R
    simp only [TicketSupply.digit,Code.time_bind,Code.time_step,Code.time_ret,Code.time_pure,
      Code.val_bind,Code.val_pure,chooseAt_time,cost,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Request.cost]
    omega

theorem slot_spec (i : ℕ) (hi : i ≤ levels p.H) :
    Covers h b (slot i) (TicketSupply.digit (periodAt i)) := by
  constructor
  · exact fun _ => rfl
  · intro r hr
    simp only [slot,Code.val_ret,List.mem_singleton] at hr
    subst r
    exact ⟨hi.trans (level_bound p),(tower_fits p hi).2⟩
  · intro R
    rw [TicketSupply.digit,Code.val_bind,Code.val_step,Code.val_ret,periodAt_val]
    rfl
  · intro L R
    simp only [slot,TicketSupply.digit,Code.time_bind,Code.time_step,Code.time_ret,
      Code.val_ret,periodAt_time,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Request.cost]
    omega

def masks : Builder :=
  table (fun i : ↥(range (levels p.H - 1)) => mask d i)
    (fromZero (d.L-1) (congrArg (· - 1) d.levels_eq))

def cuts : Builder := table (fun j : ↥(Icc 1 p.H) => cut d j) (fromOne p.H)

def split (i a : ℕ) : Builder :=
  pair (option d i a) (table (fun _ => slot (i+1)) (finKeys (d.width i a) (d.width_val _ _)))

def plan : Builder :=
  table (fun i : ↥(range (levels p.H)) =>
    table (fun a : ↥(starts p.H p.r (i+1)) => split d i a) (d.rowKeys (i+1)))
    (fromZero d.L d.levels_eq)

def commands : Builder := pair (masks d) (pair (cuts d) (plan d))

theorem specification : Covers h b (commands d) (TicketSupply.row d) := by
  apply combine
  · apply onTable
    exact fun i => mask_spec d i
  apply combine
  · apply onTable
    exact cut_spec d
  apply onTable
  intro i
  apply onTable
  intro a
  apply combine (option_spec d i a)
  apply onTable
  exact fun _ => slot_spec _ (mem_range.mp i.property)

def build (p : Profile h b) : Code (List Request) := do
  let d ← prepare p
  commands d []

theorem valid (p : Profile h b) : ∀ r ∈ (build p).val, r.Valid h b := by
  rw [build,Code.val_bind]
  exact (specification (prepare p).val).valid

theorem value (p : Profile h b) :
    (build p).val.map Request.maximum = (TicketSupply.supply p).val := by
  rw [build,Code.val_bind,TicketSupply.supply,Code.val_bind,
    (specification (prepare p).val).val,List.append_nil]

theorem length (p : Profile h b) : (build p).val.length ≤ TicketLoop.cells h := by
  rw [← List.length_map (f := Request.maximum),value,TicketSupply.supply_val]
  exact TicketDigits.cells_le p

theorem time (p : Profile h b) :
    (build p).time + cost (build p).val ≤ 8*(TicketSupply.supply p).time := by
  rw [build,Code.time_bind,Code.val_bind,TicketSupply.supply,Code.time_bind]
  have := (specification (prepare p).val).time [] []
  omega

end DFVS.Flat.RadixList
