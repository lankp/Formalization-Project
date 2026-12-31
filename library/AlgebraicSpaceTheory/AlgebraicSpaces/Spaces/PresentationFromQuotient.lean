/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PresentationFromQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.KernelPair
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleFpqcLocalAtTarget
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable.FpqcLocal
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# A quotient that is an algebraic space is presented by its relation

Let `S` be a scheme, and let `s, t : R ⟶ U` be morphisms of the big fppf site of `S` which form an
étale equivalence relation on `U`.  Then `R` is the fibre product `U ×_{U/R} U`.  If the quotient
map `U ⟶ U/R` is representable, then it is surjective and étale.  This holds if `U/R` is an
algebraic space.

## Main definitions

* `AlgebraicGeometry.Space.relation`: the pre-relation `R ⟶ U ×_S U` of `t` and `s`.
* `AlgebraicGeometry.Space.quotientMap`: the quotient map `h_U ⟶ U/R`.

## Main results

* `AlgebraicGeometry.Space.quotientMap_isPullback`: `R` is the fibre product `U ×_{U/R} U`.
* `AlgebraicGeometry.Space.relativelyRepresentable_quotientMap_of_isAlgebraicSpace`,
  `AlgebraicGeometry.Space.quotientMap_surjective_of_relativelyRepresentable`,
  `AlgebraicGeometry.Space.quotientMap_etale_of_relativelyRepresentable`: the properties of the
  quotient map.

## References

* [Stacks Project, Tag 02WV](https://stacks.math.columbia.edu/tag/02WV)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DCAG.Groupoids

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {R U : BigFppfOver B S hS} (s t : R ⟶ U)

/-- The pre-relation on `U` over `S` with target map `t` and source map `s`. -/
noncomputable abbrev relation : PreRelation
    ((Over.post B.inclusion).obj R) ((Over.post B.inclusion).obj U) :=
  prod.lift ((Over.post B.inclusion).map t) ((Over.post B.inclusion).map s)

/-- The quotient map from `U` to the quotient sheaf `U/R`. -/
@[stacks 02WW "canonical quotient map"]
noncomputable def quotientMap :
    yoneda.obj U ⟶
      (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) (relation B S hS s t)).obj :=
  yonedaEquiv.symm
    ((toQuotientSheaf (BigFppfOver.topology B S hS)
      (Over.post B.inclusion) (relation B S hS s t)).app (op U)
      (𝟙 ((Over.post B.inclusion).obj U)))

/-- The quotient map is that of the pre-relation on the `S`-scheme of `U`. -/
theorem quotientMap_eq_quotientChart :
    quotientMap B S hS s t = quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U
      (relation B S hS s t) :=
  yonedaEquiv_symm_app_toQuotientSheaf _ _ _ _

/-- For an étale equivalence relation, `R` is the fibre product `U ×_{U/R} U`. -/
@[stacks 02WV "kernel pair"]
theorem quotientMap_isPullback
    [IsEtaleEquivalenceRelation (relation B S hS s t)] :
    IsPullback (yoneda.map t) (yoneda.map s)
      (quotientMap B S hS s t) (quotientMap B S hS s t) := by
  have := mono_of_isEtaleEquivalenceRelation (relation B S hS s t)
  rw [quotientMap_eq_quotientChart]
  exact isPullback_quotientChart _ _ _
    (isPreEquivalenceRelation_of_isEtaleEquivalenceRelation _)
    (prod.lift_fst _ _).symm (prod.lift_snd _ _).symm

/-- If the quotient sheaf is an algebraic space, then the quotient map is representable. -/
theorem relativelyRepresentable_quotientMap_of_isAlgebraicSpace
    (hQ : IsAlgebraicSpace B S hS
      (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) (relation B S hS s t)).obj) :
    yoneda.relativelyRepresentable (quotientMap B S hS s t) :=
  (Functor.relativelyRepresentable.diag_iff (F := yoneda)
    (X := (quotientSheaf (BigFppfOver.topology B S hS)
      (Over.post B.inclusion) (relation B S hS s t)).obj)).1
    hQ.diagonal_representable _

/-- Let `P` be a property of morphisms of schemes which is stable under base change and fppf local
on the target.  If the target map of the relation has `P` and the quotient map is representable,
then the quotient map has `P`. -/
private theorem presheaf_quotientMap (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    [IsEtaleEquivalenceRelation (relation B S hS s t)]
    (hrep : yoneda.relativelyRepresentable (quotientMap B S hS s t))
    (hP : P (relation B S hS s t).target.left) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (quotientMap B S hS s t) := by
  rw [quotientMap_eq_quotientChart] at hrep ⊢
  set π := quotientChart (BigFppfOver.topology B S hS) _ U (relation B S hS s t)
  have : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) π :=
    isLocallySurjective_quotientChart _ _ _ _
  refine MorphismProperty.relative_of_snd hrep fun V g ↦ ?_
  have hπ : Sieve.overEquiv V (Presheaf.imageSieve π (yonedaEquiv g)) ∈ B.topology V.left :=
    (GrothendieckTopology.mem_over_iff _ _).1
      (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) π (yonedaEquiv g))
  obtain ⟨E, hE, hT⟩ := exists_covering_refining_sieve B hπ
  have hE' : (E.map B.inclusion).presieve₀ ∈ Scheme.fppfPrecoverage (B.inclusion.obj V.left) := by
    simpa [IsFppfCovering, Scheme.fppfPrecoverage, PreZeroHypercover.presieve₀_map] using
      B.isFppfCovering_of_isCovering hE
  refine (MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd (P := P) hE'
    (f := (BigFppfOver.toScheme B S hS).map (hrep.snd g))).2 ?_
  rintro _ _ _ ⟨i⟩
  let k : Over.mk (E.f i ≫ V.hom) ⟶ V := Over.homMk (E.f i)
  obtain ⟨x, hx⟩ : Presheaf.imageSieve π (yonedaEquiv g) k :=
    (Sieve.overEquiv_iff _ (E.f i)).1 (hT _ _ ⟨i⟩)
  obtain ⟨d, p₁, p₂, sq, ⟨_, h⟩, -⟩ := exists_isPullback_quotientChart B S hS U
    (relation B S hS s t) _ x
  rw [← yoneda_map_comp_eq_of_app_eq_map π k g hx] at sq
  have sq' := sq.of_right' (hrep.isPullback g)
  obtain ⟨l, hl⟩ := yoneda.map_surjective ((hrep.isPullback g).lift (yoneda.map p₁)
    (yoneda.map p₂ ≫ yoneda.map k) (by rw [sq.w, Category.assoc]))
  rw [← hl] at sq'
  have sq'' := (sq'.of_map_of_faithful yoneda).map (BigFppfOver.toScheme B S hS)
  have hk := (P.cancel_left_of_respectsIso sq''.isoPullback.inv _).2
    (MorphismProperty.of_isPullback h hP)
  rwa [sq''.isoPullback_inv_snd] at hk

/-- If the quotient map of an étale equivalence relation is representable, then it is surjective. -/
@[stacks 02WV "surjective"]
theorem quotientMap_surjective_of_relativelyRepresentable
    [IsEtaleEquivalenceRelation (relation B S hS s t)]
    (hrep : yoneda.relativelyRepresentable (quotientMap B S hS s t)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientMap B S hS s t) :=
  presheaf_quotientMap B S hS s t (@Surjective.{u}) hrep (surjective_target _)

/-- If the quotient map of an étale equivalence relation is representable, then it is étale. -/
@[stacks 02WV "étale"]
theorem quotientMap_etale_of_relativelyRepresentable
    [IsEtaleEquivalenceRelation (relation B S hS s t)]
    (hrep : yoneda.relativelyRepresentable (quotientMap B S hS s t)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientMap B S hS s t) :=
  presheaf_quotientMap B S hS s t (@Etale.{u}) hrep inferInstance

end AlgebraicGeometry.Space
