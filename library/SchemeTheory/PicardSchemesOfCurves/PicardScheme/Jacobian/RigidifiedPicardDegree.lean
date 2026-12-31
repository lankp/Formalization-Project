/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/RigidifiedPicardDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.Degree.Curve
public import SchemeTheory.PicardSchemesOfCurves.Degree.Relative
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.RigidifiedPicardFunctor
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.Varieties.Curve.DegreeFieldExtension
import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange

/-!
# The rigidified Picard functor in degree zero

Let $f \colon X \to S$ be a proper morphism whose fibres have dimension at most one, with a section
$\sigma$. For an $S$-scheme $T$ a Picard class of $X_T = X \times_S T$ has a degree on every fibre
over $T$. The rigidified classes of degree zero on all fibres form a subfunctor
$\operatorname{Pic}^0_{X/S,\sigma}$ of the rigidified Picard functor, which is a Zariski sheaf if
the latter is.

## Main definitions

* `DCAG.RigidifiedPicard.degree`: the degree of a Picard class of $X_T$ as a function on $T$.
* `DCAG.RigidifiedPicard.groupZero`: the rigidified classes of degree zero on every fibre.
* `DCAG.RigidifiedPicard.functorZero`: the functor $\operatorname{Pic}^0_{X/S,\sigma}$.

## Main results

* `DCAG.RigidifiedPicard.degree_smallSchemePullbackClassHom_bcMap`: the degree is compatible with
  base change.
* `DCAG.RigidifiedPicard.isSheaf_functorZero`: the functor is a Zariski sheaf.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- If the fibres of `f` have dimension at most one, so do those of `X_T ⟶ T`. -/
theorem topologicalKrullDim_fiber_bcProj_le [LocallyOfFiniteType f]
    (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1) (T : Over S) (t : T.left) :
    topologicalKrullDim ↥((bcProj f T).fiber t) ≤ 1 := by
  let : Algebra (S.residueField (T.hom t)) (T.left.residueField t) :=
    (T.hom.residueFieldMap t).hom.toAlgebra
  have h := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f T.hom) t
  have hf : LocallyOfFiniteType (f.fiberToSpecResidueField (T.hom t)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  exact (@topologicalKrullDim_baseChange (S.residueField (T.hom t)) (T.left.residueField t)
    _ _ _ _ _ _ _ _ h hf).trans_le (hdim _)

variable [IsProper f] (hdim : ∀ s : S, topologicalKrullDim ↥(f.fiber s) ≤ 1)

/-- The base change `X_T ⟶ T` of a proper morphism is proper. -/
instance isProper_bcProj (T : Over S) : IsProper (bcProj f T) :=
  inferInstanceAs (IsProper (pullback.snd _ _))

/-- The degree of a Picard class of `X_T` on the fibres of `X_T ⟶ T`, as a function on `T`. -/
def degree (T : Over S) : DCAG.Picard.smallOfScheme (bc f T) →+ (T.left → ℤ) :=
  (relativeInvertibleDegreeHom (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T)).comp
    (smallEquiv (bc f T)).toAddMonoidHom

/-- The value of `degree` at `t` is the degree of the class on the fibre over `t`. -/
theorem degree_apply (T : Over S) (x : DCAG.Picard.smallOfScheme (bc f T)) (t : T.left) :
    degree f hdim T x t =
      relativeInvertibleDegreeHomAt (bcProj f T) (topologicalKrullDim_fiber_bcProj_le f hdim T) t
        (smallEquiv (bc f T) x) :=
  rfl

/-- **The degree on the fibres is compatible with base change.** -/
theorem degree_smallSchemePullbackClassHom_bcMap {T U : Over S} (g : T ⟶ U)
    (x : DCAG.Picard.smallOfScheme (bc f U)) :
    degree f hdim T (DCAG.Picard.smallSchemePullbackClassHom (bcMap f g) x) =
      degree f hdim U x ∘ g.left := by
  simp only [degree, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    smallEquiv_smallSchemePullbackClassHom]
  exact relativeInvertibleDegreeHom_schemePullbackClass_of_isPullback (bcMap_isPullback_proj f g)
    _ _ _

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The group `Pic⁰_{X/S,σ}(T)` of the rigidified classes of degree zero on every fibre of
`X_T ⟶ T`. -/
def groupZero (T : Over S) : AddSubgroup (group f σ hσ T) :=
  ((degree f hdim T).comp (group f σ hσ T).subtype).ker

/-- A rigidified class lies in `Pic⁰_{X/S,σ}(T)` if and only if its degree is zero at every point of
`T`. -/
theorem mem_groupZero_iff (T : Over S) (x : group f σ hσ T) :
    x ∈ groupZero f hdim σ hσ T ↔ ∀ t : T.left, degree f hdim T x t = 0 := by
  exact AddMonoidHom.mem_ker.trans funext_iff

/-- The pullback along a morphism of `S`-schemes preserves the rigidified classes of degree zero. -/
theorem groupMap_mem_groupZero {T U : Over S} (g : T ⟶ U) (x : group f σ hσ U)
    (hx : x ∈ groupZero f hdim σ hσ U) : groupMap f σ hσ g x ∈ groupZero f hdim σ hσ T := by
  rw [mem_groupZero_iff] at hx ⊢
  intro t
  rw [coe_groupMap, degree_smallSchemePullbackClassHom_bcMap]
  exact hx _

/-- The *rigidified Picard functor in degree zero* `Pic⁰_{X/S,σ}` on the category of `S`-schemes,
with values in groups. It is an abbreviation, so that the results on `subfunctor` apply. -/
abbrev functorZero : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  subfunctor f σ hσ (groupZero f hdim σ hσ) fun g x hx ↦ groupMap_mem_groupZero f hdim σ hσ g x hx

/-- **The functor `Pic⁰_{X/S,σ}` is a Zariski sheaf** if `𝒪_T ⟶ π_* 𝒪_{X_T}` is an isomorphism for
all `T`, where `π : X_T ⟶ T` is the projection. -/
theorem isSheaf_functorZero (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S) (functorZero f hdim σ hσ ⋙ forget GrpCat) := by
  refine isSheaf_subfunctor f σ hσ hOiso _ _ fun {T ι U} g hg x hx ↦ ?_
  rw [Scheme.ofArrows_mem_precoverage_iff] at hg
  rw [mem_groupZero_iff]
  intro t
  obtain ⟨i, u, rfl⟩ := hg.1 t
  have h := (mem_groupZero_iff f hdim σ hσ (U i) _).1 (hx i) u
  rwa [coe_groupMap, degree_smallSchemePullbackClassHom_bcMap] at h

end DCAG.RigidifiedPicard

end
