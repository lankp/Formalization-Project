/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Picard.EssentiallySmall.Invertible
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentAlgebraCongr
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ZariskiSeparated

/-!
# The sets of classes of quadruples are small

Let `𝒜` be a graded algebra on a scheme `S`. The set `F_d(T)` of strict equivalence classes of
quadruples `(d, f, L, ψ)` over `T` is small. Indeed the isomorphism classes of invertible sheaves on
`T` form a small set, a quadruple is strictly equivalent to one for each invertible sheaf isomorphic
to `L`, and for a given `L` the maps `ψ` form a small set.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.congrModule`: the quadruple with an
  isomorphic invertible sheaf.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_congrModule`: this
  quadruple is strictly equivalent to the given one.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.small_quotient`: the set of classes over a
  given `f : T ⟶ S` is small.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.small`: the set `F_d(T)` is small.

## References

* [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-! ### Transporting a quadruple along an isomorphism of its invertible module -/

/-- The map `ψ` for `L'` given by a map `ψ` for `L` and an isomorphism `e : L ≅ L'`. -/
def Twisting.congrModule (ψ : Twisting f A d L) (e : L ≅ L') : Twisting f A d L' where
  app i := ψ.app i ≫ (congrIso e i).hom
  app_mul i j := by
    refine Eq.trans (congrArg
      (fun z ↦ z ≫ SheafOfModules.GradedAlgebra.mulSheaf (laurent L') i j)
      (MonoidalCategory.tensorHom_comp_tensorHom (ψ.app i) (ψ.app j)
        (congrIso e i).hom (congrIso e j).hom).symm) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun z ↦ (ψ.app i ⊗ₘ ψ.app j) ≫ z)
      (congrIso_mulSheaf e i j).symm) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (fun z ↦ z ≫ (congrIso e (i + j)).hom) (ψ.app_mul i j)) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    exact congrArg (fun z ↦ inv (pullbackTensorComparison
        (ringedSpaceHom f) (A.piece (i * d)) (A.piece (j * d))) ≫ z)
      (Category.assoc _ _ _)
  app_one := by
    refine Eq.trans ?_ (ψ.app_one.trans ((oneHom_laurent L).trans (oneHom_laurent L').symm))
    exact congrArg (fun z ↦ DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
      (pullbackFunctor (ringedSpaceHom f)).map
        (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ z)
      (Category.comp_id (ψ.app 0))

/-- The components are those of `ψ` followed by the isomorphisms of the tensor powers. -/
@[simp] theorem Twisting.congrModule_app (ψ : Twisting f A d L) (e : L ≅ L') (i : ℤ) :
    (ψ.congrModule e).app i = ψ.app i ≫ (congrIso e i).hom := rfl

/-- The quadruple with the invertible sheaf `L'` given by a quadruple with the invertible sheaf `L`
and an isomorphism `L ≅ L'`. -/
def Quadruple.congrModule (P : Quadruple f A d) (e : P.L ≅ L') : Quadruple f A d where
  L := L'
  isInvertible := ‹_›
  twisting := P.twisting.congrModule e
  epi_app_one := by
    let := P.epi_app_one
    exact epi_comp _ _

/-- A quadruple is strictly equivalent to the one given by an isomorphism of its invertible
sheaf. -/
theorem Quadruple.strictlyEquivalent_congrModule (P : Quadruple f A d) (e : P.L ≅ L') :
    Quadruple.StrictlyEquivalent P (P.congrModule e) :=
  (Quadruple.strictlyEquivalent_iff_exists_hom P (P.congrModule e)).mpr
    ⟨laurentCongrIso e, fun _ ↦ rfl⟩

/-! ### The smallness of the sets of classes -/

/-- The set of strict equivalence classes of quadruples over a given morphism `f : T ⟶ S` is
small. -/
theorem Quadruple.small_quotient (f : T ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ) :
    Small.{u} (Quotient (Quadruple.setoid f A d)) := by
  have := DCAG.SheafOfModules.essentiallySmall_isInvertible
    T.toRingedSpace.presheaf (isSheafStruct T)
  obtain ⟨Q, hQs, hQle, hQiso⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{u}
    (DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T))
  have := hQs
  refine small_of_surjective (f := fun x :
      (Σ X : Subtype Q, {ψ : @Twisting T S f A d X.1 (hQle X.1 X.2) //
        Epi (@Twisting.app T S f A d X.1 (hQle X.1 X.2) ψ 1)}) =>
      Quotient.mk (Quadruple.setoid f A d)
        { L := x.1.1, isInvertible := hQle x.1.1 x.1.2, twisting := x.2.1,
          epi_app_one := x.2.2 }) ?_
  intro q
  refine Quotient.inductionOn q fun P ↦ ?_
  obtain ⟨L₀, hL₀, ⟨e⟩⟩ := hQiso P.L P.isInvertible
  let : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L₀ :=
    hQle L₀ hL₀
  refine ⟨⟨⟨L₀, hL₀⟩, ⟨P.twisting.congrModule e, (P.congrModule e).epi_app_one⟩⟩, ?_⟩
  exact Quotient.sound (Quadruple.strictlyEquivalent_equivalence.symm
      (Quadruple.strictlyEquivalent_congrModule P e))

/-- The set `F_d(T)` is small. -/
instance Fd.small (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    (d : ℤ) (T : Scheme.{u}) : Small.{u} (Fd A d T) := by
  have : ∀ g : T ⟶ S, Small.{u} (Quotient (Quadruple.setoid g A d)) :=
    fun g ↦ Quadruple.small_quotient g A d
  exact inferInstanceAs (Small.{u} (Σ g : T ⟶ S, Quotient (Quadruple.setoid g A d)))

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
