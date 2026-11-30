import Mathlib

/-! A finite counterexample to both questions in MathOverflow 180252.
The definition and universe-polymorphic composition statement follow Aryan Poonacha's
competition statement proposal. The counterexample and its verification are given below. -/

namespace UniversalPosetMaps
universe u v w

def Universal {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]
    (f : X →o Y) : Prop :=
  ∀ k : X →o Y, ∃ x : X, k x = f x

/-- The two chains have a common bottom. Their upper endpoints are distinct. -/
inductive X | bot | a₁ | a₂ | b | c | t₁ | t₂ deriving DecidableEq
/-- Identifying the two upper endpoints produces a common top. -/
inductive Y | bot | a₁ | a₂ | b | c | top deriving DecidableEq
/-- The two lower branch points are now identified as well. -/
inductive Z | bot | a | b | c | top deriving DecidableEq

instance : Fintype X := ⟨{.bot, .a₁, .a₂, .b, .c, .t₁, .t₂}, by intro x; cases x <;> decide⟩
instance : Fintype Y := ⟨{.bot, .a₁, .a₂, .b, .c, .top}, by intro y; cases y <;> decide⟩
instance : Fintype Z := ⟨{.bot, .a, .b, .c, .top}, by intro z; cases z <;> decide⟩

def X.coord : X → ℕ × ℕ
  | .bot => (0,0) | .a₁ => (1,0) | .a₂ => (0,1)
  | .b => (2,0) | .c => (0,2) | .t₁ => (3,0) | .t₂ => (0,3)
def Y.coord : Y → ℕ × ℕ
  | .bot => (0,0) | .a₁ => (1,0) | .a₂ => (0,1)
  | .b => (2,0) | .c => (0,2) | .top => (2,2)
def Z.coord : Z → ℕ × ℕ
  | .bot => (0,0) | .a => (1,1) | .b => (2,1) | .c => (1,2) | .top => (2,2)

instance : PartialOrder X := PartialOrder.lift X.coord (fun x y => (by decide : ∀ i j, X.coord i = X.coord j → i = j) x y)
instance : PartialOrder Y := PartialOrder.lift Y.coord (fun x y => (by decide : ∀ i j, Y.coord i = Y.coord j → i = j) x y)
instance : PartialOrder Z := PartialOrder.lift Z.coord (fun x y => (by decide : ∀ i j, Z.coord i = Z.coord j → i = j) x y)
instance (x y : X) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.coord ≤ y.coord))
instance (x y : Y) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.coord ≤ y.coord))
instance (x y : Z) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.coord ≤ y.coord))
instance (x y : X) : Decidable (x < y) := decidable_of_iff _ lt_iff_le_not_ge.symm
instance (x y : Y) : Decidable (x < y) := decidable_of_iff _ lt_iff_le_not_ge.symm
instance (x y : Z) : Decidable (x < y) := decidable_of_iff _ lt_iff_le_not_ge.symm

def f₀ : X → Y
  | .bot => .bot | .a₁ => .a₁ | .a₂ => .a₂ | .b => .b | .c => .c | .t₁ | .t₂ => .top
def g₀ : Y → Z
  | .bot => .bot | .a₁ | .a₂ => .a | .b => .b | .c => .c | .top => .top
def k₀ : X → Z
  | .bot => .a | .a₁ | .b | .t₁ => .c | .a₂ | .c | .t₂ => .b

def f : X →o Y := ⟨f₀, fun {x y} => (by decide : ∀ a b, a ≤ b → f₀ a ≤ f₀ b) x y⟩
def g : Y →o Z := ⟨g₀, fun {x y} => (by decide : ∀ a b, a ≤ b → g₀ a ≤ g₀ b) x y⟩
def k : X →o Z := ⟨k₀, fun {x y} => (by decide : ∀ a b, a ≤ b → k₀ a ≤ k₀ b) x y⟩

/-- Starting from the bottom, lift the current value of the competing map whenever
there is not yet a coincidence. Strict ascent terminates in the finite source. -/
theorem f_universal : Universal f := by
  intro h
  have step : ∀ x y, f x < y → ∃ x', x < x' ∧ f x' = y := by decide
  have go (x : X) : f x ≤ h x → ∃ t, h t = f t := by
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      intro hle
      rcases hle.lt_or_eq with hlt | eq
      · obtain ⟨x', hgt, heq⟩ := step x (h x) hlt
        exact ih x' hgt (heq.trans_le (h.monotone hgt.le))
      · exact ⟨x, eq.symm⟩
  exact go .bot ((by decide : ∀ y, f .bot ≤ y) (h .bot))

/-- The second map has the dual lifting property, starting from the top. -/
theorem g_universal : Universal g := by
  intro h
  have step : ∀ y z, z < g y → ∃ y', y' < y ∧ g y' = z := by decide
  have go (y : Y) : h y ≤ g y → ∃ t, h t = g t := by
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      intro hle
      rcases hle.lt_or_eq with hlt | eq
      · obtain ⟨y', hlt', heq⟩ := step y (h y) hlt
        exact ih y' hlt' ((h.monotone hlt'.le).trans_eq heq.symm)
      · exact ⟨y, eq⟩
  exact go .top ((by decide : ∀ z, z ≤ g .top) (h .top))


def liftMap {A B : Type} [PartialOrder A] [PartialOrder B] (h : A →o B) :
    ULift.{u} A →o ULift.{v} B :=
  ⟨fun x => ⟨h x.down⟩, fun {_ _} hh => h.monotone hh⟩

theorem liftUniversal {A B : Type} [PartialOrder A] [PartialOrder B] {h : A →o B}
    (huniv : Universal h) : Universal (liftMap.{u,v} h) := by
  intro j
  let j₀ : A →o B := ⟨fun a => (j ⟨a⟩).down, fun {_ _} hh => j.monotone hh⟩
  obtain ⟨a, ha⟩ := huniv j₀
  exact ⟨⟨a⟩, ULift.ext _ _ ha⟩

theorem composition_fails :
    ¬ (∀ (X : Type u) (Y : Type v) (Z : Type w)
        [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
        (f : X →o Y) (g : Y →o Z),
        Universal f → Universal g → Universal (g.comp f)) := by
  intro closure
  have compUniv := closure _ _ _ (liftMap f) (liftMap g)
    (liftUniversal f_universal) (liftUniversal g_universal)
  obtain ⟨x, hx⟩ := compUniv (liftMap k)
  exact (by decide : ∀ x, k x ≠ g (f x)) x.down (congrArg ULift.down hx)


/-- A coincidence with the product would give a coincidence with the composition. -/
theorem product_fails : Universal f ∧ Universal g ∧ ¬ Universal (f.prodMap g) := by
  refine ⟨f_universal, g_universal, ?_⟩
  intro hu
  let avoid : X × Y →o Y × Z :=
    ⟨fun p => (p.2, k p.1), fun _ _ h => ⟨h.2, k.monotone h.1⟩⟩
  obtain ⟨⟨x,y⟩, coinc⟩ := hu avoid
  have h₁ : y = f x := congrArg Prod.fst coinc
  have h₂ : k x = g y := congrArg Prod.snd coinc
  exact (by decide : ∀ x, k x ≠ g (f x)) x (h₁ ▸ h₂)

end UniversalPosetMaps
