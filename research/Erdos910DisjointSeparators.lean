import Erdos910InfiniteSeparator
import Erdos910CutParameter

/-! Continuum many disjoint countable compact separators in each uncountable compact set. -/

namespace Erdos910DisjointSeparators
open Set Topology TopologicalSpace Function Cardinal Erdos910CutPoints
open scoped Cardinal
abbrev Cantor := ℕ → Bool

private def splice (a b : Cantor) (k : ℕ) : Bool :=
  if k % 2 = 0 then a (k / 2) else b (k / 2)

private theorem even_coord (a b : Cantor) (k : ℕ) : splice a b (2*k) = a k := by
  simp [splice]

private theorem odd_coord (a b : Cantor) (k : ℕ) : splice a b (2*k+1) = b k := by
  have v : (2*k+1)%2 = 1 := by omega
  have d : (2*k+1)/2 = k := by omega
  simp [splice,v,d]

/-- Any uncountable compact subset of a separable metric space contains
continuum many disjoint uncountable compact subsets. -/
theorem slices {T : Type} [MetricSpace T] [SecondCountableTopology T] {K : Set T}
    (kc : IsCompact K) (ku : ¬ K.Countable) :
    ∃ L : Cantor → Set T, (∀ a, L a ⊆ K ∧ IsCompact (L a) ∧ ¬ (L a).Countable) ∧
      ∀ a b, a ≠ b → Disjoint (L a) (L b) := by
  obtain ⟨i,hi,sub,_⟩ := Erdos910CutParameter.exists_thin_embedding kc ku
  let f (a b : Cantor) := i (splice a b)
  have cf (a : Cantor) : Continuous (f a) := by
    apply hi.continuous.comp
    apply continuous_pi
    intro k
    by_cases isEven : k % 2 = 0
    · simpa [splice,isEven] using (continuous_const : Continuous (fun _ : Cantor => a (k/2)))
    · simpa [splice,isEven] using (continuous_apply (k/2) : Continuous (fun b : Cantor => b (k/2)))
  have inj (a : Cantor) : Injective (f a) := by
    intro b c eq
    funext k
    simpa only [odd_coord] using congrFun (hi.injective eq) (2*k+1)
  refine ⟨fun a => range (f a),?_,?_⟩
  · intro a
    refine ⟨by rintro _ ⟨b,rfl⟩; exact sub (mem_range_self _),isCompact_range (cf a),?_⟩
    intro small
    have sz : 𝔠 ≤ #(range (f a)) := by rw [mk_range_eq _ (inj a)]; simp [Cantor]
    exact aleph0_lt_continuum.not_ge (sz.trans small.le_aleph0)
  · intro a b ne
    rw [disjoint_left]
    rintro _ ⟨c,rfl⟩ ⟨d,eq⟩
    apply ne
    funext k
    simpa only [even_coord] using congrFun (hi.injective eq.symm) (2*k)

/-- A set of cardinality less than the continuum misses an entire uncountable
compact subset of each uncountable compact set. -/
theorem avoids_small {T : Type} [MetricSpace T] [SecondCountableTopology T] {K P : Set T}
    (kc : IsCompact K) (ku : ¬ K.Countable) (small : #P < 𝔠) :
    ∃ L ⊆ K, IsCompact L ∧ ¬ L.Countable ∧ Disjoint L P := by
  classical
  obtain ⟨L,props,dis⟩ := slices kc ku
  by_cases hit : ∃ a, Disjoint (L a) P
  · obtain ⟨a,avoid⟩ := hit
    exact ⟨L a,(props a).1,(props a).2.1,(props a).2.2,avoid⟩
  push Not at hit
  choose f inL inP using fun a => not_disjoint_iff.mp (hit a)
  let g (a : Cantor) : P := ⟨f a,inP a⟩
  have gi : Injective g := by
    intro a b eq
    by_contra ne
    have same : f a = f b := congrArg Subtype.val eq
    exact disjoint_left.mp (dis a b ne) (inL a) (same ▸ inL b)
  have bound : 𝔠 ≤ #P := by simpa [Cantor] using mk_le_of_injective gi
  exact (small.not_ge bound).elim

/-- A candidate with fewer than continuum many cuts must have continuum many
pairwise disjoint countably infinite compact separators inside each uncountable
compact subset, none of which contains a finite separator. -/
theorem necessary {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    (cutsmall : #(cutPoints (univ : Set X)) < 𝔠) {K : Set X} (kc : IsCompact K) (ku : ¬ K.Countable) :
    ∃ S : Cantor → Set X, (∀ a, S a ⊆ K ∧ IsCompact (S a) ∧ (S a).Countable ∧
      (S a).Infinite ∧ ¬ IsPreconnected (S a)ᶜ ∧ ∀ F ⊆ S a, F.Finite → IsConnected Fᶜ) ∧
      ∀ a b, a ≠ b → Disjoint (S a) (S b) := by
  obtain ⟨L,props,dis⟩ := slices kc ku
  choose S sl _ sc small inf bad fin using fun a => Erdos910InfiniteSeparator.necessary xc xn copies
    cutsmall (props a).2.1 (props a).2.2 (countable_empty : (∅ : Set X).Countable)
  exact ⟨S,fun a => ⟨(sl a).trans (props a).1,sc a,small a,inf a,bad a,fin a⟩,
    fun a b ne => (dis a b ne).mono (sl a) (sl b)⟩

/-- Even after excluding any set of size strictly less than the continuum,
the family of pairwise disjoint separators can still be constructed. -/
theorem necessary_avoiding {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (xc : IsConnected X) (xn : X.Nontrivial)
    (copies : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X))
    (cutsmall : #(cutPoints (univ : Set X)) < 𝔠) {K P : Set X}
    (kc : IsCompact K) (ku : ¬ K.Countable) (small : #P < 𝔠) :
    ∃ S : Cantor → Set X, (∀ a, S a ⊆ K ∧ Disjoint (S a) P ∧ IsCompact (S a) ∧
      (S a).Countable ∧ (S a).Infinite ∧ ¬ IsPreconnected (S a)ᶜ ∧
      ∀ F ⊆ S a, F.Finite → IsConnected Fᶜ) ∧
      ∀ a b, a ≠ b → Disjoint (S a) (S b) := by
  obtain ⟨L,lk,lc,lu,away⟩ := avoids_small kc ku small
  obtain ⟨S,good,dis⟩ := necessary xc xn copies cutsmall lc lu
  exact ⟨S,fun a => ⟨(good a).1.trans lk,away.mono_left (good a).1,(good a).2⟩,dis⟩

end Erdos910DisjointSeparators
