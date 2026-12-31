/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/AbelMapComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, texts, proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.AbelMap.FibreEuler
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FamilyDivisor
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Representable
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Basic
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension

/-!
# The Abel map

Let $X$ be a geometrically irreducible smooth proper curve of genus $g$ over a field $k$. The
degree-$d$ component $\operatorname{Pic}^d_{X/k}$ of the Picard functor contains the class of an
invertible module on $X_T$ if and only if the module has Euler characteristic $d + 1 - g$ on every
fibre of $X_T \to T$. The *Abel map*
$$\gamma_d \colon \operatorname{Hilb}^d_{X/k} \to \operatorname{Pic}^d_{X/k}$$
sends a relative effective divisor $D$ of degree $d$ to the class of $\mathcal{O}(D)$.

## Main definitions

* `DCAG.AbelMap.HasFibreEuler`: the Euler characteristic of a module on the fibres of $X_T \to T$.
* `DCAG.AbelMap.IsDegreeComponent`: the property of a subfunctor of the Picard functor to be the
  degree-$d$ component.
* `DCAG.AbelMap.abelMap`: the Abel map.

## Main results

* `DCAG.AbelMap.homEquiv_comp_abelMap`: the Abel map sends the $T$-point of the Hilbert scheme
  of a divisor $D$ to the class of $\mathcal{O}(D)$.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Divisors (divisorSheaf IsEffectiveCartierDivisor)
open DCAG.FibreCohomology (fibreCohomology)
open DCAG.PicardFunctor (picardFunctor toPicardFunctor baseChange baseChangeMap picardMap testMap)

universe u

namespace DCAG.AbelMap

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)

/-- The module `L` on `X_T` has Euler characteristic `n` on the fibres of `X_T ⟶ T`:
`dim H⁰(X_t, L_t) - dim H¹(X_t, L_t) = n` for every point `t` of `T`. -/
def HasFibreEuler (T : BigFppfOver B (Spec (.of k)) hk) (L : (baseChange B hX hk f T).Modules)
    (n : ℤ) : Prop :=
  ∀ t : B.inclusion.obj T.left,
    (Module.finrank ((B.inclusion.obj T.left).residueField t)
        (fibreCohomology (pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)) L t 0) : ℤ) -
      Module.finrank ((B.inclusion.obj T.left).residueField t)
        (fibreCohomology (pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)) L t 1) = n

/-- The subfunctor `P` of the Picard functor is the *degree-`d` component* `Pic^d_{X/k}`: it
contains the class of an invertible module `L` on `X_T` if and only if `L` has Euler characteristic
`d + 1 - g` on the fibres of `X_T ⟶ T`, where `g` is the genus of `X`. -/
def IsDegreeComponent (d : ℤ) (P : Subfunctor (picardFunctor B hX hk f)) : Prop :=
  ∀ (T : BigFppfOver B (Spec (.of k)) hk) (L : (baseChange B hX hk f T).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible (baseChange B hX hk f T).presheaf
      (DCAG.RingedSpace.structureIsSheaf (baseChange B hX hk f T).toRingedSpace) L),
    (toPicardFunctor B hX hk f).app (op T)
        (DCAG.SheafOfModules.picardClass _ _ L hL) ∈ P.obj (op T) ↔
      HasFibreEuler B hX hk f T L (d + 1 - genus (B.inclusion.map f))

variable [IsCurve k (B.inclusion.map f)] [Smooth (B.inclusion.map f)]

/-- A smooth curve of the site is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_one : SmoothOfRelativeDimension 1 (B.inclusion.map f) :=
  smoothOfRelativeDimension_one_of_isCurve k _

variable (H : BigFppfOver B (Spec (.of k)) hk) {d : ℕ}
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) d)

/-- The class of the universal divisor pulls back along a `T`-point of the Hilbert scheme to the
class of the divisor of this point. -/
theorem picardMap_universal {T : BigFppfOver B (Spec (.of k)) hk} (t : T ⟶ H) :
    picardMap B hX hk f t (hH.family (𝟙 _)).picardClass =
      (hH.family (testMap B hk t)).picardClass := by
  refine DCAG.Hilbert.HilbertFamily.schemePullbackClass_picardClass
    (hH.family (𝟙 (Over.mk (B.inclusion.map H.hom)))) (hH.family (testMap B hk t))
    (baseChangeMap B hX hk f t) ?_
  have h := hH.naturality (testMap B hk t) (𝟙 (Over.mk (B.inclusion.map H.hom)))
  rwa [Category.comp_id] at h

variable [GeometricallyIrreducible (B.inclusion.map f)] [IsProper (B.inclusion.map f)]

/-- **The sheaf `𝒪(D)` of a relative effective divisor of degree `d` has Euler characteristic
`d + 1 - g` on the fibres.** -/
theorem hasFibreEuler_hilbertFamily (T : BigFppfOver B (Spec (.of k)) hk)
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) d) :
    HasFibreEuler B hX hk f T (divisorSheaf D.ideal) (d + 1 - genus (B.inclusion.map f)) :=
  fibreEuler_divisorSheaf (B.inclusion.map f) (IsPullback.of_hasPullback _ _) D.ideal
    D.isFiniteLocallyFreeOfRank

variable {P : Subfunctor (picardFunctor B hX hk f)} (hP : IsDegreeComponent B hX hk f d P)

include hP in
/-- **The class of `𝒪(D)` lies in the degree-`d` component**, for a relative effective divisor `D`
of degree `d`. -/
theorem toPicardFunctor_picardClass_mem (T : BigFppfOver B (Spec (.of k)) hk)
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) d) :
    (toPicardFunctor B hX hk f).app (op T) D.picardClass ∈ P.obj (op T) :=
  have := D.isEffectiveCartierDivisor
  (hP T (divisorSheaf D.ideal) (DCAG.Divisors.isInvertible_invertibleSheaf_picard D.ideal)).2
    (by exact_mod_cast hasFibreEuler_hilbertFamily B hX hk f T D)

/-- The class of `𝒪(D)` as an element of `Pic^d_{X/k}(T)`, for a relative effective divisor `D` of
degree `d`. -/
def familyPoint (T : BigFppfOver B (Spec (.of k)) hk)
    (D : DCAG.Hilbert.HilbertFamily (Over.mk (B.inclusion.map f))
      (Over.mk (B.inclusion.map T.hom)) d) : P.toFunctor.obj (op T) :=
  ⟨_, toPicardFunctor_picardClass_mem B hX hk f hP T D⟩

variable {Pd : BigFppfOver B (Spec (.of k)) hk} (R : P.toFunctor.RepresentableBy Pd)

/-- **The Abel map** `γ_d : Hilb^d_{X/k} ⟶ Pic^d_{X/k}`: the morphism given by the class of `𝒪(D)`
for the universal divisor `D`. -/
@[stacks 0BA0 "(4), the morphism"]
def abelMap : H ⟶ Pd :=
  R.homEquiv.symm (familyPoint B hX hk f hP H (hH.family (𝟙 _)))

/-- **The Abel map sends the point of a relative effective divisor `D` of degree `d` on `X_T` to the
class of `𝒪(D)`.** -/
@[stacks 0BA0 "(4)"]
theorem homEquiv_comp_abelMap {T : BigFppfOver B (Spec (.of k)) hk} (t : T ⟶ H) :
    R.homEquiv (t ≫ abelMap B hX hk f H hH hP R) =
      familyPoint B hX hk f hP T (hH.family (testMap B hk t)) := by
  rw [R.homEquiv_comp, abelMap, Equiv.apply_symm_apply]
  refine Subtype.ext ?_
  change (picardFunctor B hX hk f).map t.op
      ((toPicardFunctor B hX hk f).app (op H) (hH.family (𝟙 _)).picardClass) =
    (toPicardFunctor B hX hk f).app (op T) (hH.family (testMap B hk t)).picardClass
  rw [← picardMap_universal B hX hk f H hH t]
  exact (DCAG.PicardFunctor.toPicardFunctor_app_naturality B hX hk f t _).symm

end DCAG.AbelMap

end
