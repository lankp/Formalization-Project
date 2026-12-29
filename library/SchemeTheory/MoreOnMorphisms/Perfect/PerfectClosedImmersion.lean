/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.MoreOnMorphisms.Perfect.Morphism
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.RingTheory.PseudoCoherentMap.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalCriterion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import SchemeTheory.Schemes.Sheaves.Cohomology.StrictlyPerfect.AffineFiniteProjective
public import Preliminaries.Tags.StacksAttribute
import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
import Preliminaries.MoreOnAlgebra.PerfectPresentation

/-!
# The direct image of the structure sheaf under a perfect closed immersion

Let `i : Z ⟶ X` be a closed immersion of schemes which is perfect, that is, locally of finite
type and such that the induced map on sections over any compatible pair of affine opens is a
perfect ring map. Then `i_*𝒪_Z` is a perfect `𝒪_X`-module: the complex consisting of it in
degree zero is a perfect object of the derived category of `𝒪_X`-modules.

## Implementation notes

The proof is the local one: on an affine open `V ⊆ X` the preimage `i⁻¹V` is again affine, and
the map on sections `Γ(X, V) ⟶ Γ(Z, i⁻¹V)` is both surjective — because `i` is a closed
immersion — and a perfect ring map — because `i` is perfect. A surjective perfect ring map
presents its target as a perfect module over its source, so `Γ(Z, i⁻¹V)` admits a finite
resolution by finite projective `Γ(X, V)`-modules; the associated complex of modules on
`Spec Γ(X, V)` is strictly perfect, and transporting it along `V ≅ Spec Γ(X, V)` produces a
strictly perfect model of `(i_*𝒪_Z)|_V`. The local criterion for perfectness then concludes.

Surjectivity of the map on sections is used through a presentation with no variables: the
polynomial algebra on the empty type over `Γ(X, V)` surjects onto `Γ(Z, i⁻¹V)`, which is what
pseudo-coherence of a ring map refers to, and the empty polynomial algebra is identified with the
base ring. This is why no base change of the perfectness of `i` along the open immersion
`V ⟶ X` is needed: the defining condition of a perfect morphism already speaks about the affine
opens `i⁻¹V ⊆ Z` and `V ⊆ X` of the original schemes, and the comparison of `V` with
`Spec Γ(X, V)` is `AlgebraicGeometry.Scheme.Opens.toSpecΓ_naturality`.

Two derived categories of modules are in play and they use different models. The derived
categories of modules over a ring, and those of modules on the affine schemes and open subspaces
occurring locally, are the standard ones, since that is the model in which perfectness of a ring
map and of a module over a ring are stated. The derived category of `𝒪_X`-modules, in which the
conclusion lives, is left arbitrary, exactly as in the local criterion for perfectness; the two
meet only where that criterion is applied.

The modules on an open subscheme and the modules on the corresponding open subspace of the
underlying ringed space are identified by
`DCAG.AlgebraicGeometry.PerfectCohomology.restrictModulesIsoRestrict`, and the direct image
along `i` commutes with restriction to `V` by
`DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso`.

## References

* [Stacks Project, Tag 0G2E](https://stacks.math.columbia.edu/tag/0G2E)
* [Stacks Project, Tag 0687](https://stacks.math.columbia.edu/tag/0687)
* [Stacks Project, Tag 068Y](https://stacks.math.columbia.edu/tag/068Y)
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open AlgebraicGeometry.RingedSpace (restrictModules)

namespace AlgebraicGeometry

universe u d

attribute [local instance] HasDerivedCategory.standard

/-! ### Strictly perfect local models -/

/-- **Strict perfection is preserved by the inverse image along an isomorphism of schemes.**
The inverse image is a left adjoint, hence preserves the finite coproducts and the retracts
witnessing that a module is a direct summand of a finite free one. -/
private theorem isStrictlyPerfect_pullback_of_iso
    {A B : Scheme.{u}} (e : A ≅ B)
    (P : CochainComplex (OXMod.{u, u} B.toRingedSpace) ℤ)
    (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect (((Scheme.Modules.pullback e.hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) := by
  let F := Scheme.Modules.pullback e.hom
  let adj := Scheme.Modules.pullbackPushforwardAdjunction e.hom
  let : F.Additive := by infer_instance
  let : F.IsLeftAdjoint := adj.isLeftAdjoint
  let eUnit : F.obj (SheafOfModules.unit B.ringCatSheaf) ≅
      SheafOfModules.unit A.ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback e.hom).symm.app _ ≪≫
      Scheme.Modules.restrictUnitIso e.hom
  refine ⟨?_, ?_⟩
  · exact hP.bounded.subset fun i hi hzero => hi (F.map_isZero hzero)
  · intro i
    change StrictlyPerfect.IsDirectSummandOfFiniteFree (F.obj (P.X i))
    obtain ⟨n, ⟨r⟩⟩ := (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract
      (X := B.toRingedSpace) (E := P.X i)).mp (hP.directSummand i)
    let : PreservesColimitsOfShape (Discrete (ULift.{u} (Fin n))) F :=
      adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
    let fam : Discrete (ULift.{u} (Fin n)) ⥤ OXMod.{u, u} B.toRingedSpace :=
      Discrete.functor (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit B.ringCatSheaf)
    let fam' : Discrete (ULift.{u} (Fin n)) ⥤ OXMod.{u, u} A.toRingedSpace :=
      Discrete.functor (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit A.ringCatSheaf)
    let : HasColimitsOfShape (Discrete (ULift.{u} (Fin n)))
        (OXMod.{u, u} B.toRingedSpace) := inferInstance
    let eFam : fam ⋙ F ≅ fam' := Discrete.natIso (fun _ => eUnit)
    let eCop := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (fam ⋙ F)) (colimit.isColimit fam') eFam
    let eFree : F.obj (StrictlyPerfect.finiteFree B.toRingedSpace n) ≅
        StrictlyPerfect.finiteFree A.toRingedSpace n :=
      F.mapIso (StrictlyPerfect.finiteFreeIsoFree B.toRingedSpace n) ≪≫
      (@preservesColimitIso _ _ _ _ F _ _ fam
        (adj.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit)
        (HasColimitsOfShape.has_colimit fam)) ≪≫ eCop ≪≫
      (StrictlyPerfect.finiteFreeIsoFree A.toRingedSpace n).symm
    exact (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract
      (X := A.toRingedSpace) (E := F.obj (P.X i))).mpr
      ⟨n, ⟨(r.map F).trans eFree.retract⟩⟩

/-- **A perfect module over a ring has a strictly perfect model on the spectrum.** A bounded
resolution of the module by finite projective modules becomes, under `M ↦ M^~`, a strictly
perfect complex representing the module placed in degree zero. -/
private theorem exists_isStrictlyPerfect_tilde_model
    {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (hM : DCAG.Perfect.IsPerfectModule (R := R) M) :
    ∃ P : CochainComplex (OXMod.{u, u} (Spec R).toRingedSpace) ℤ,
      IsStrictlyPerfect P ∧ Nonempty (DerivedCategory.Q.obj P ≅
        (DerivedCategory.singleFunctor
          (OXMod.{u, u} (Spec R).toRingedSpace) 0).obj
            ((AlgebraicGeometry.tilde.functor R).obj M)) := by
  change DCAG.Perfect.IsPerfect
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) at hM
  obtain ⟨P, a, b, hGE, hLE, hfinite, hprojective, ⟨e⟩⟩ := hM
  let F : ModuleCat.{u} R ⥤ OXMod.{u, u} ((Spec R).toRingedSpace) :=
    AlgebraicGeometry.tilde.functor R
  let : P.IsStrictlyGE a := hGE
  let : P.IsStrictlyLE b := hLE
  let : F.Additive := inferInstanceAs (AlgebraicGeometry.tilde.functor R).Additive
  let : PreservesFiniteLimits F :=
    AlgebraicGeometry.tilde.preservesFiniteLimits R
  let : PreservesFiniteColimits F :=
    DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor R
  let T := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite := by
    apply Set.Finite.subset (Set.finite_Icc a b)
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    have hia : ¬ i < a := fun hia => hi (P.isZero_of_isStrictlyGE a i hia)
    have hib : ¬ b < i := fun hib => hi (P.isZero_of_isStrictlyLE b i hib)
    exact ⟨le_of_not_gt hia, le_of_not_gt hib⟩
  have hT : IsStrictlyPerfect T :=
    DCAG.AffineTilde.isStrictlyPerfect_tildeComplex_of_projective P hbdd
      (fun i => ⟨hfinite i, hprojective i⟩)
  let eSingle := (F.mapDerivedCategorySingleFunctor 0).app M
  let eTilde : F.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ≅
      DerivedCategory.Q.obj T :=
      F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategoryFactors.app P)
  exact ⟨T, hT, ⟨eTilde.symm ≪≫ eSingle⟩⟩

/-! ### Comparison of the direct image with a tilde -/

/-- **Restriction of modules along an open immersion preserves finite limits.** The underlying
presheaf of the restriction is the restriction of the underlying presheaf, and restricting a
presheaf along a functor on opens is computed sectionwise. -/
private lemma preservesFiniteLimits_restrictFunctor {A B : Scheme.{u}}
    (f : A ⟶ B) [IsOpenImmersion f] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  have : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.toPresheaf B) :=
    preservesLimitsOfSize_shrink _
  have : PreservesFiniteLimits (Scheme.Modules.toPresheaf B) := inferInstance
  have : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj f.opensFunctor.op) := inferInstance
  have e : Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf A ≅
      Scheme.Modules.toPresheaf B ⋙
        (Functor.whiskeringLeft _ _ _).obj f.opensFunctor.op := Iso.refl _
  have : PreservesFiniteLimits
      (Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf A) :=
    preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf A)

end AlgebraicGeometry

end
