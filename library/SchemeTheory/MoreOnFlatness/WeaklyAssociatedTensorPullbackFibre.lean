/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/WeaklyAssociatedTensorPullbackFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.TensorFibreSetInclusion
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback

/-!
# Weakly associated points of a tensor product and the relative assassin

Let $f : X → S$ be locally of finite type, let $F$ be a quasi-coherent $\mathcal O_X$-module of
finite type that is flat over $S$ at $x$ and let $G$ be an $\mathcal O_S$-module. If $x$ is weakly
associated to $F ⊗ f^* G$, then $x$ is in the relative assassin of $F$ over $S$.

## Main results

*
  `isAssociatedPrimeStacks_closedFibre_of_isWeaklyAssociatedPrime_tensorProduct_of_finite`:
  the statement for local rings
* `DCAG.Divisors.mem_relativeAssassin_of_isWeaklyAssociatedPoint_tensorPullback_of_finiteType`: the
  statement for schemes

## References

* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
* [Stacks Project, Tag 05IH](https://stacks.math.columbia.edu/tag/05IH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace DCAG.WeaklyAssociatedPrimes

/-- Let `R → B` be a local homomorphism of local rings essentially of finite type, let `N` be a
finite `B`-module flat over `R` and let `M` be an `R`-module. If the maximal ideal of `B` is weakly
associated to `N ⊗[R] M`, then it is an associated prime of `N ⧸ 𝔪_R N`. -/
theorem isAssociatedPrimeStacks_closedFibre_of_isWeaklyAssociatedPrime_tensorProduct_of_finite
    {R B : Type u} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
    [Algebra R B] [IsLocalHom (algebraMap R B)]
    {N : Type u} [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]
    [Module.Finite B N] [Module.Flat R N]
    {M : Type u} [AddCommGroup M] [Module R M]
    [IsNoetherianRing (B ⧸ Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R))]
    (hess : IsEssentiallyOfFiniteType R B (algebraMap R B))
    (hq : IsWeaklyAssociatedPrime B (N ⊗[R] M) (IsLocalRing.maximalIdeal B)) :
    IsStrictlyAssociatedPrime B
      (N ⧸ (Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R) • (⊤ : Submodule B N)))
      (IsLocalRing.maximalIdeal B) := by
  let J := Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R)
  have : ((IsLocalRing.maximalIdeal B).comap (algebraMap R B)).IsPrime := Ideal.IsPrime.comap _
  have hw : IsWeaklyAssociatedPrime B (N ⧸ (J • (⊤ : Submodule B N)))
    (IsLocalRing.maximalIdeal B) :=
    (LinearEquiv.isWeaklyAssociatedPrime_iff (closedFibreTensorResidueFieldLinearEquiv N) _).mp
      ((isWeaklyAssociatedPrime_tensorResidueField_congr (N := N)
        (IsLocalRing.maximalIdeal_comap (algebraMap R B)) (IsLocalRing.maximalIdeal B)).mp
        (isWeaklyAssociatedPrime_tensorResidueField_of_finiteModule R B M N hess _ hq))
  have hsurj : Function.Surjective (algebraMap B (B ⧸ J)) := Ideal.Quotient.mk_surjective
  have hcomap : (Ideal.map (algebraMap B (B ⧸ J)) (IsLocalRing.maximalIdeal B)).comap
      (algebraMap B (B ⧸ J)) = IsLocalRing.maximalIdeal B := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot,
      Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact sup_eq_left.mpr (Ideal.map_le_iff_le_comap.mpr
      (IsLocalRing.maximalIdeal_comap (algebraMap R B)).ge)
  have h := (DCAG.Divisors.isAssociatedPrimeStacks_comap_surjective_iff hsurj _).mp
    ((isWeaklyAssociatedPrime_iff_isStrictlyAssociatedPrime _).mp
      ((isWeaklyAssociatedPrime_comap_iff_of_surjective hsurj _).mpr (hcomap ▸ hw)))
  rwa [hcomap] at h

end DCAG.WeaklyAssociatedPrimes

namespace DCAG.Divisors

open DCAG.WeaklyAssociatedPrimes

/-- If the maximal ideal of `𝒪_{X, x}` is weakly associated to `F_x ⊗ M` for a module `M` over
`𝒪_{S, f x}`, then `x` is in the relative assassin of `F`. -/
private theorem mem_relativeAssassin_of_isWeaklyAssociatedPrime_tensor_stalk
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X)
    (hF : IsFlatOverAt f.toLRSHom.toShHom F x)
    (M : Type u) [AddCommGroup M] [Module (S.presheaf.stalk (f x)) M]
    (hT : letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
        (f.stalkMap x).hom.toAlgebra
      letI : Module (S.presheaf.stalk (f x))
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
        Module.compHom _ (f.stalkMap x).hom
      haveI : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      IsWeaklyAssociatedPrime (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x ⊗[S.presheaf.stalk (f x)] M)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x))) :
    x ∈ relativeAssassin f F := by
  let R := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let φ : R →+* B := (f.stalkMap x).hom
  let : Algebra R B := φ.toAlgebra
  let : IsLocalHom φ := f.toLRSHom.prop x
  let N := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat R N := hF
  have : Module.Finite B N := SheafOfModules.finite_stalk X.sheaf F x
  have : Algebra.EssFiniteType R B := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap f x
  have hess : IsEssentiallyOfFiniteType R B (algebraMap R B) := by
    obtain ⟨T, T', hT, hLoc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra R B).mp inferInstance
    exact ⟨T, inferInstance, (algebraMap R T).toAlgebra, hT, T',
      (algebraMap T B).toAlgebra, ⟨IsScalarTower.of_algebraMap_eq' rfl, hLoc⟩⟩
  have : IsNoetherianRing
      (B ⧸ Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R)) := by
    have := AlgebraicGeometry.isLocallyNoetherian_fiber_of_locallyOfFiniteType f (f x)
    exact isNoetherianRing_of_ringEquiv _ (quotientStalkEquivFiberStalk f x).symm
  have key :=
    isAssociatedPrimeStacks_closedFibre_of_isWeaklyAssociatedPrime_tensorProduct_of_finite
      (R := R) (B := B) (N := N) (M := M) hess hT
  rw [mem_relativeAssassin_iff_isAssociatedPoint_asFiber, isAssociatedPoint_pullback_fiberι_iff]
  rwa [RingHom.algebraMap_toAlgebra] at key

/-- Let `f : X ⟶ S` be locally of finite type, let `F` be a quasi-coherent module of finite type on
`X` that is flat over `S` at `x` and let `G` be a module on `S`. If `x` is weakly associated to
`F ⊗ f^* G`, then `x` is in the relative assassin of `F` over `S`. -/
theorem mem_relativeAssassin_of_isWeaklyAssociatedPoint_tensorPullback_of_finiteType
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) (G : S.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x : X)
    (hF : IsFlatOverAt f.toLRSHom.toShHom F x)
    (hx : IsWeaklyAssociatedPoint
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toLocallyRingedSpace.toRingedSpace)).presheaf,
          ((X.toLocallyRingedSpace.toRingedSpace)).IsSheaf⟩).obj (F)).obj
            (((Scheme.Modules.pullback f).obj G)))) x) :
    x ∈ relativeAssassin f F :=
  mem_relativeAssassin_of_isWeaklyAssociatedPrime_tensor_stalk f F x hF _
    ((isWeaklyAssociatedPoint_tensorPullback_iff f F G x).mp hx)

end DCAG.Divisors

end
