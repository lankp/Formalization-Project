/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexMapOfARefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongASliceFunctor
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
import Preliminaries.Tags.StacksAttribute

/-!
# The map of Čech complexes given by a refinement

Let `f : U ⟶ V` be a morphism of a category `C`, and let `{U_i ⟶ U}` and `{V_j ⟶ V}` be families of
morphisms. A morphism of families over `f` is a map `s` of the index sets with morphisms
`U_i ⟶ V_{s(i)}` over `f`. It gives, for every presheaf `F` on `C`, a morphism of Čech complexes
from that of `{V_j ⟶ V}` to that of `{U_i ⟶ U}`.

## Main definitions

* `DCAG.CechSite.cechProductMap`: the morphism of the iterated fibre products.
* `DCAG.CechSite.cechComplexMap`: the morphism of Čech complexes.

## Main results

* `DCAG.CechSite.isZero_cechCohomology_singleton_of_iso`: the vanishing of the Čech cohomology of a
  family with one member depends only on the member as an object over the target.

## References

* [Stacks Project, Tag 03F4](https://stacks.math.columbia.edu/tag/03F4)
-/

@[expose] public section

universe w w' v v' u u'

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local implicit_reducible] CategoryTheory.PreZeroHypercover.singleton

variable {C : Type u} [Category.{v} C] {U V : C} (E : PreZeroHypercover.{w} U)
  (G : PreZeroHypercover.{w'} V) {f : U ⟶ V} (φ : E.HomOver G f)

/-- The morphism `U_i ⟶ V_{s(i)}` of a morphism of families, over `V`. -/
def homOverMap (i : E.I₀) : (Over.map f).obj (Over.mk (E.f i)) ⟶ Over.mk (G.f (φ.s₀ i)) :=
  Over.homMk (φ.h₀ i) (φ.w₀ i)

/-- The morphism `U_{i_0} ×_U ⋯ ×_U U_{i_n} ⟶ V_{s(i_0)} ×_V ⋯ ×_V V_{s(i_n)}` given by a morphism
of families. -/
noncomputable def cechProductMap (n : ℕ) (i : Fin (n + 1) → E.I₀)
    [∀ i : Fin (n + 1) → E.I₀, HasProduct fun a ↦ Over.mk (E.f (i a))]
    [∀ i : Fin (n + 1) → G.I₀, HasProduct fun a ↦ Over.mk (G.f (i a))] :
    (∏ᶜ fun a ↦ Over.mk (E.f (i a))).left ⟶ (∏ᶜ fun a ↦ Over.mk (G.f (φ.s₀ (i a)))).left :=
  (cechProductMapAlong E G (Over.map f) φ.s₀ (homOverMap E G φ) i).left

variable [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct fun a ↦ Over.mk (E.f (i a))]
  [∀ (n : ℕ) (i : Fin (n + 1) → G.I₀), HasProduct fun a ↦ Over.mk (G.f (i a))]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A] [HasProducts.{w'} A]

/-- The morphism of Čech complexes given by a morphism of families over `f : U ⟶ V`. -/
@[stacks 03F4]
noncomputable def cechComplexMap (F : Cᵒᵖ ⥤ A) : cechComplex G F ⟶ cechComplex E F :=
  sliceCechComplexMapAlong E G (Over.map f) φ.s₀ (homOverMap E G φ) ((Over.forget V).op ⋙ F)

/-- The component of the morphism of Čech complexes at `(i_0, …, i_n)` is the projection to the
factor at `(s(i_0), …, s(i_n))` and then the restriction to the fibre product. -/
theorem cechComplexMap_f_Pi_π (F : Cᵒᵖ ⥤ A) (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    (cechComplexMap E G φ F).f n ≫
        Pi.π (fun i : Fin (n + 1) → E.I₀ ↦ F.obj (op (∏ᶜ fun a ↦ Over.mk (E.f (i a))).left)) i =
      Pi.π (fun j : Fin (n + 1) → G.I₀ ↦ F.obj (op (∏ᶜ fun a ↦ Over.mk (G.f (j a))).left))
          (φ.s₀ ∘ i) ≫
        F.map (cechProductMap E G φ n i).op :=
  sliceCechComplexMapAlong_f_comp_π E G (Over.map f) φ.s₀ (homOverMap E G φ)
    ((Over.forget V).op ⋙ F) n i

omit [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct fun a ↦ Over.mk (E.f (i a))]
  [∀ (n : ℕ) (i : Fin (n + 1) → G.I₀), HasProduct fun a ↦ Over.mk (G.f (i a))]
  [Preadditive A] [HasProducts.{w'} A] in
/-- Let `X ⟶ U` and `Y ⟶ U` be isomorphic over `U`. If the Čech cohomology of `F` for `{Y ⟶ U}`
vanishes in degree `p`, then so does that for `{X ⟶ U}`. -/
theorem isZero_cechCohomology_singleton_of_iso [HasFiniteWidePullbacks C] [Abelian A] {X Y : C}
    (h₁ : X ⟶ U) (h₂ : Y ⟶ U) (ε : Over.mk h₁ ≅ Over.mk h₂) (F : Cᵒᵖ ⥤ A) (p : ℕ)
    (h : IsZero (cechCohomology (PreZeroHypercover.singleton.{w} h₂) F p)) :
    IsZero (cechCohomology (PreZeroHypercover.singleton.{w} h₁) F p) := by
  exact h.of_iso ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) p).mapIso
    (sliceCechComplexIsoAlong (PreZeroHypercover.singleton.{w} h₁)
      (PreZeroHypercover.singleton.{w} h₂) (𝟭 (Over U)) id (fun _ ↦ ε.hom)
      ((Over.forget U).op ⋙ F) Function.bijective_id
      fun _ i ↦ isIso_cechProductMapAlong _ _ _ _ _ i).symm)

end DCAG.CechSite
