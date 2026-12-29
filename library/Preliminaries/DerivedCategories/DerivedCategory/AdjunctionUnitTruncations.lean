/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/AdjunctionUnitTruncations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit

/-!
# Units of adjunctions between derived categories, detected on cohomology objects

Let `F : D(A) ⥤ D(B)` and `G : D(B) ⥤ D(A)` be triangulated functors between derived
categories of abelian categories with `F ⊣ G`, let `F` be t-exact and let `P` be a property of
objects of `A`. Suppose the unit `η : 𝟭 ⟶ F ⋙ G` is an isomorphism at `G[n]` for every `G`
satisfying `P` and every `n`. Then `η` is an isomorphism at every bounded below object all of
whose cohomology objects satisfy `P`; and, granted that the objects with such cohomology (and
their images under `F`) are derived limits of their towers of truncations `τ_{≥ -n}`, at every
such object at all.

This is the formal part of the argument of Stacks 0DGR: there `F = Lε_X^*`, `G = Rε_{X,*}` and
the cohomology objects are those of `Lπ_X^*K` for `K` in `D_QCoh(𝒪_X)`.

## Implementation notes

Only the long exact cohomology sequences of the truncation triangles are used, together with
the naturality of `η`; the compatibility of `η` with the shift is never needed. In each
truncation triangle `τ_{≤ n} X ⟶ X ⟶ τ_{≥ n+1} X` one of the two outer terms has vanishing
cohomology in the two degrees around the degree under consideration, so the relevant map on
cohomology is an isomorphism both for the triangle and for its image under `F ⋙ G`, and `H^q(η)`
is compared with `H^q(η)` at a smaller object.

The derived categories are arbitrary models (`HasDerivedCategory` instances), so nothing here
depends on a choice of model.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated

namespace DCAG.DerivedCategory.AdjunctionUnitTruncations

/-! ### Cohomology along the two maps of a distinguished triangle -/

section Homology

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, the first map is an isomorphism on
`H^q` as soon as `H^{q-1}(X₃)` and `H^q(X₃)` vanish. -/
theorem isIso_homologyMap_mor₁_of_isZero (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) (q : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C (q - 1)).obj T.obj₃))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C q).obj T.obj₃)) :
    IsIso ((DerivedCategory.homologyFunctor C q).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor C q).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT q]
    exact h₂.eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor C q).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (q - 1) q (by omega)]
    exact h₁.eq_of_src _ _
  exact isIso_of_mono_of_epi _

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, the second map is an isomorphism on
`H^q` as soon as `H^q(X₁)` and `H^{q+1}(X₁)` vanish. -/
theorem isIso_homologyMap_mor₂_of_isZero (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) (q : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C q).obj T.obj₁))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C (q + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.homologyFunctor C q).map T.mor₂) := by
  have : Epi ((DerivedCategory.homologyFunctor C q).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT q (q + 1) rfl]
    exact h₂.eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor C q).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT q]
    exact h₁.eq_of_src _ _
  exact isIso_of_mono_of_epi _

/-- The truncation triangle `τ_{≤ n} X ⟶ X ⟶ τ_{≥ n+1} X`. -/
abbrev truncTriangle (X : DerivedCategory C) (n : ℤ) : Triangle (DerivedCategory C) :=
  (DerivedCategory.TStructure.t.triangleLEGE n (n + 1) rfl).obj X

/-- The truncation triangle `τ_{≤ n} X ⟶ X ⟶ τ_{≥ n+1} X` is distinguished. -/
theorem truncTriangle_distinguished (X : DerivedCategory C) (n : ℤ) :
    truncTriangle X n ∈ distTriang (DerivedCategory C) :=
  DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n + 1) rfl X

/-- The first object `τ_{≤ n} X` of the truncation triangle lies in `D^{≤ n}`. -/
instance (X : DerivedCategory C) (n : ℤ) : (truncTriangle X n).obj₁.IsLE n :=
  inferInstanceAs (((DerivedCategory.TStructure.t.truncLE n).obj X).IsLE n)

/-- The third object `τ_{≥ n+1} X` of the truncation triangle lies in `D^{≥ n+1}`. -/
instance (X : DerivedCategory C) (n : ℤ) : (truncTriangle X n).obj₃.IsGE (n + 1) :=
  inferInstanceAs (((DerivedCategory.TStructure.t.truncGE (n + 1)).obj X).IsGE (n + 1))

/-- `H^q(τ_{≤ n} X) ⟶ H^q(X)` is an isomorphism for `q ≤ n`. -/
theorem isIso_homologyMap_truncTriangle_mor₁ (X : DerivedCategory C) (n q : ℤ) (hq : q ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor C q).map (truncTriangle X n).mor₁) :=
  isIso_homologyMap_mor₁_of_isZero _ (truncTriangle_distinguished X n) q
    (DerivedCategory.isZero_of_isGE _ (n + 1) (q - 1) (by omega))
    (DerivedCategory.isZero_of_isGE _ (n + 1) q (by omega))

/-- `H^q(X) ⟶ H^q(τ_{≥ n+1} X)` is an isomorphism for `n + 1 ≤ q`. -/
theorem isIso_homologyMap_truncTriangle_mor₂ (X : DerivedCategory C) (n q : ℤ) (hq : n < q) :
    IsIso ((DerivedCategory.homologyFunctor C q).map (truncTriangle X n).mor₂) :=
  isIso_homologyMap_mor₂_of_isZero _ (truncTriangle_distinguished X n) q
    (DerivedCategory.isZero_of_isLE _ n q hq)
    (DerivedCategory.isZero_of_isLE _ n (q + 1) (by omega))

end Homology

/-! ### The cohomology condition -/

section Condition

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Every cohomology object of `X` satisfies `P` or is zero. -/
def HomologyIn (P : ObjectProperty C) (X : DerivedCategory C) : Prop :=
  ∀ q : ℤ, P ((DerivedCategory.homologyFunctor C q).obj X) ∨
    IsZero ((DerivedCategory.homologyFunctor C q).obj X)

variable {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]

/-- Satisfying `P` or being zero is invariant under isomorphism of `H^q`. -/
private theorem prop_or_isZero_of_iso {X Y : DerivedCategory C} {q : ℤ}
    (e : (DerivedCategory.homologyFunctor C q).obj X ≅ (DerivedCategory.homologyFunctor C q).obj Y)
    (h : P ((DerivedCategory.homologyFunctor C q).obj X) ∨
      IsZero ((DerivedCategory.homologyFunctor C q).obj X)) :
    P ((DerivedCategory.homologyFunctor C q).obj Y) ∨
      IsZero ((DerivedCategory.homologyFunctor C q).obj Y) :=
  h.imp (P.prop_of_iso e) fun hX ↦ hX.of_iso e.symm

/-- If every cohomology object of `X` satisfies `P` or is zero, then so does every cohomology
object of `τ_{≤ n} X`. -/
theorem HomologyIn.truncTriangle_obj₁ {X : DerivedCategory C} (h : HomologyIn P X) (n : ℤ) :
    HomologyIn P (truncTriangle X n).obj₁ := by
  intro q
  by_cases hq : q ≤ n
  · have := isIso_homologyMap_truncTriangle_mor₁ X n q hq
    exact prop_or_isZero_of_iso (asIso ((DerivedCategory.homologyFunctor C q).map
      (truncTriangle X n).mor₁)).symm (h q)
  · exact Or.inr (DerivedCategory.isZero_of_isLE _ n q (by omega))

/-- If every cohomology object of `X` satisfies `P` or is zero, then so does every cohomology
object of `τ_{≥ n+1} X`. -/
theorem HomologyIn.truncTriangle_obj₃ {X : DerivedCategory C} (h : HomologyIn P X) (n : ℤ) :
    HomologyIn P (truncTriangle X n).obj₃ := by
  intro q
  by_cases hq : n < q
  · have := isIso_homologyMap_truncTriangle_mor₂ X n q hq
    exact prop_or_isZero_of_iso (asIso ((DerivedCategory.homologyFunctor C q).map
      (truncTriangle X n).mor₂)) (h q)
  · exact Or.inr (DerivedCategory.isZero_of_isGE _ (n + 1) q (by omega))

end Condition

/-! ### The unit on bounded and on bounded below objects -/

section Unit

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  {F : _root_.DerivedCategory A ⥤ _root_.DerivedCategory B}
  {G : _root_.DerivedCategory B ⥤ _root_.DerivedCategory A}
  (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
  (hη : ∀ M : A, P M → ∀ n : ℤ,
    IsIso (adj.unit.app ((DerivedCategory.singleFunctor A n).obj M)))

local notation "H" q => DerivedCategory.homologyFunctor A q

end Unit

/-! ### The unit on all objects -/

section Unbounded

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  [HasLimitsOfShape (Discrete ℕ) (_root_.DerivedCategory A)]
  [HasLimitsOfShape (Discrete ℕ) (_root_.DerivedCategory B)]
  {F : _root_.DerivedCategory A ⥤ _root_.DerivedCategory B}
  {G : _root_.DerivedCategory B ⥤ _root_.DerivedCategory A}
  (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
  (hη : ∀ M : A, P M → ∀ n : ℤ,
    IsIso (adj.unit.app ((DerivedCategory.singleFunctor A n).obj M)))
  (hFLE : ∀ (X : _root_.DerivedCategory A) (n : ℤ), X.IsLE n → (F.obj X).IsLE n)
  (hFGE : ∀ (X : _root_.DerivedCategory A) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
  (hA : ∀ E : _root_.DerivedCategory A, HomologyIn P E →
    IsDerivedLimit (DCAG.DerivedLimit.truncGETower A E) E)
  (hB : ∀ E : _root_.DerivedCategory A, HomologyIn P E →
    IsDerivedLimit (DCAG.DerivedLimit.truncGETower B (F.obj E)) (F.obj E))

local notation "H" q => DerivedCategory.homologyFunctor A q

end Unbounded

end DCAG.DerivedCategory.AdjunctionUnitTruncations

end
