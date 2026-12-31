/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/PullbackStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.MoreOnMorphisms.FibreStalk

/-!
# Associated points of a pullback

For a morphism of schemes `f : X ⟶ Y` and an `𝒪_Y`-module `G`, the stalk `(f^* G)_x` is `𝒪_{X, x} ⊗
G_{f x}` over `𝒪_{Y, f x}`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv`: this isomorphism, `𝒪_{X, x}`-linear.
* `DCAG.Divisors.baseChangeEquivOfBijective`, `DCAG.Divisors.baseChangeQuotEquiv`: the base change
  of a module along a bijective or a surjective ring map.

## Main results

* `DCAG.Divisors.isAssociatedPoint_pullback_iff`: `x` is associated to `f^* G` if and only if the
  maximal ideal of `𝒪_{X, x}` is an associated prime of `𝒪_{X, x} ⊗ G_{f x}`.
* `DCAG.Divisors.associatedPoints_pullback_of_iso`: `Ass(ψ^* G) = ψ⁻¹(Ass(G))` for an isomorphism
  `ψ`.
* `DCAG.Divisors.isAssociatedPoint_pullback_fiberι_iff`: the associated points of the restriction
  of `F` to a fibre, by the quotients `F_x / 𝔪_{f x} F_x`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 02OJ](https://stacks.math.columbia.edu/tag/02OJ)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The stalk at `x` of the pullback of an `𝒪_Y`-module `G` along `f : X ⟶ Y` is the base change of
the stalk of `G` at `f x` along the map of local rings ([Stacks, Tag 0098]). -/
noncomputable def pullbackStalkEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules) (x : X) :
    letI : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    TopCat.Presheaf.stalk (C := Ab.{u}) ((pullback f).obj G).val.presheaf x
        ≃ₗ[X.presheaf.stalk x]
      TensorProduct (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (f.base x)) :=
  (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom G x).choose

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.Divisors

/-! ### Transport of the associated-prime condition -/

/-- Being a strict associated prime is invariant under a linear equivalence. -/
theorem isAssociatedPrimeStacks_of_linearEquiv_iff {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (p : Ideal R) :
    IsStrictlyAssociatedPrime R M p ↔ IsStrictlyAssociatedPrime R N p := by
  have ann (m : M) : (⊥ : Submodule R N).colon (Submodule.span R {e m}) =
      (⊥ : Submodule R M).colon (Submodule.span R {m}) := by
    ext r
    simp only [Submodule.mem_colon_span_singleton, Submodule.mem_bot, ← e.map_smul,
      e.map_eq_zero_iff]
  refine ⟨fun ⟨hp, m, hm⟩ ↦ ⟨hp, e m, (ann m).trans hm⟩, fun ⟨hp, n, hn⟩ ↦ ⟨hp, e.symm n, ?_⟩⟩
  rw [← ann, e.apply_symm_apply, hn]

/-- Along a surjective ring map `R → S`, association of an ideal of `S` to an `S`-module is
association of its contraction to the same module read over `R`. -/
theorem isAssociatedPrimeStacks_comap_surjective_iff {R S M : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (q : Ideal S) :
    IsStrictlyAssociatedPrime S M q ↔
      IsStrictlyAssociatedPrime R M (q.comap (algebraMap R S)) := by
  have ann (m : M) : (⊥ : Submodule R M).colon (Submodule.span R {m}) =
      ((⊥ : Submodule S M).colon (Submodule.span S {m})).comap (algebraMap R S) := by
    ext r
    simp only [Submodule.mem_colon_span_singleton, Submodule.mem_bot, Ideal.mem_comap,
      algebraMap_smul]
  refine ⟨fun ⟨hp, m, hm⟩ ↦ ⟨hp.comap _, m, (ann m).trans (congrArg (Ideal.comap _) hm)⟩, ?_⟩
  rintro ⟨hp, m, hm⟩
  refine ⟨?_, m, Ideal.comap_injective_of_surjective _ hs ((ann m).symm.trans hm)⟩
  have h := Ideal.map_isPrime_of_surjective (f := algebraMap R S) hs
    (show RingHom.ker (algebraMap R S) ≤ q.comap (algebraMap R S) from
      fun r hr ↦ by simpa only [Ideal.mem_comap, RingHom.mem_ker.mp hr] using q.zero_mem)
  rwa [Ideal.map_comap_of_surjective _ hs] at h

/-! ### Base change along a bijective or surjective ring map -/

/-- Base change along a bijective ring map does nothing: if `algebraMap A B` is bijective then
`B ⊗[A] M` is `M`, `A`-linearly. -/
noncomputable def baseChangeEquivOfBijective {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hbij : Function.Bijective (algebraMap A B))
    (M : Type*) [AddCommGroup M] [Module A M] :
    (B ⊗[A] M) ≃ₗ[A] M :=
  (TensorProduct.congr (AlgEquiv.ofBijective (Algebra.ofId A B) hbij).toLinearEquiv.symm
    (LinearEquiv.refl A M)).trans (TensorProduct.lid A M)

/-- Base change along a surjective ring map is a quotient: if `algebraMap A B` is surjective
then `B ⊗[A] M` is `M ⧸ (ker • M)`, `A`-linearly. -/
noncomputable def baseChangeQuotEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B))
    (M : Type*) [AddCommGroup M] [Module A M] :
    (B ⊗[A] M) ≃ₗ[A] M ⧸ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A M)) :=
  (TensorProduct.congr
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hsurj).toLinearEquiv.symm
      (LinearEquiv.refl A M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker (algebraMap A B)))

/-- Along a surjective local homomorphism `A → B`, the maximal ideal of `B` is associated to a
`B`-module `P` exactly when that of `A` is associated to any `A`-linear model of `P`. -/
private theorem isAssociatedPrimeStacks_maximalIdeal_iff_of_surjective {A B P N : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
    [AddCommGroup N] [Module A N] (hs : Function.Surjective (algebraMap A B)) (e : P ≃ₗ[A] N) :
    IsStrictlyAssociatedPrime B P (IsLocalRing.maximalIdeal B) ↔
      IsStrictlyAssociatedPrime A N (IsLocalRing.maximalIdeal A) := by
  have : IsLocalHom (algebraMap A B) := IsLocalHom.of_surjective _ hs
  rw [isAssociatedPrimeStacks_comap_surjective_iff hs, IsLocalRing.maximalIdeal_comap]
  exact isAssociatedPrimeStacks_of_linearEquiv_iff e _

/-- Along a bijective local homomorphism the maximal ideal is associated to a base change
exactly when it is associated to the original module. -/
theorem isAssociatedPrimeStacks_baseChange_bijective_iff {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hbij : Function.Bijective (algebraMap A B))
    (M : Type*) [AddCommGroup M] [Module A M] :
    IsStrictlyAssociatedPrime B (B ⊗[A] M) (IsLocalRing.maximalIdeal B) ↔
      IsStrictlyAssociatedPrime A M (IsLocalRing.maximalIdeal A) := by
  exact isAssociatedPrimeStacks_maximalIdeal_iff_of_surjective hbij.surjective
    (baseChangeEquivOfBijective hbij M)

/-- Along a surjective local homomorphism, the maximal ideal of the target is associated to the base
change of `M` if and only if the maximal ideal of the source is associated to `M ⧸ (ker • M)`. -/
theorem isAssociatedPrimeStacks_baseChange_surjective_iff {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B))
    (M : Type*) [AddCommGroup M] [Module A M] :
    IsStrictlyAssociatedPrime B (B ⊗[A] M) (IsLocalRing.maximalIdeal B) ↔
      IsStrictlyAssociatedPrime A (M ⧸ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A M)))
        (IsLocalRing.maximalIdeal A) := by
  exact isAssociatedPrimeStacks_maximalIdeal_iff_of_surjective hsurj
    (baseChangeQuotEquiv hsurj M)

/-! ### Associated points of a pullback -/

/-- A point `x` of `X` is associated to the pullback `f^* G` of an `𝒪_Y`-module along `f : X ⟶ Y`
exactly when the maximal ideal of `𝒪_{X, x}` is an associated prime of the base-changed stalk `𝒪_{X,
x} ⊗_{𝒪_{Y, f x}} G_{f x}`. -/
theorem isAssociatedPoint_pullback_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (G : Y.Modules) (x : X) :
    letI : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    IsAssociatedPoint ((Scheme.Modules.pullback f).obj G) x ↔
      IsStrictlyAssociatedPrime (X.presheaf.stalk x)
        (TensorProduct (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (f.base x)))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :=
  isAssociatedPrimeStacks_of_linearEquiv_iff (Scheme.Modules.pullbackStalkEquiv f G x) _

/-- For an isomorphism of schemes `ψ : X ≅ Y` and an `𝒪_Y`-module `G`, the associated points of `ψ^*
G` are the preimage of the associated points of `G`: `Ass(ψ^* G) = ψ⁻¹(Ass(G))`. -/
theorem associatedPoints_pullback_of_iso {X Y : Scheme.{u}} (ψ : X ≅ Y) (G : Y.Modules) :
    associatedPoints ((Scheme.Modules.pullback ψ.hom).obj G) =
      ψ.hom ⁻¹' associatedPoints G := by
  ext x
  have hiso : IsIso (ψ.hom.stalkMap x) :=
    ((isIso_iff_isIso_stalkMap ψ.hom).mp inferInstance).2 x
  have hbij : Function.Bijective (ψ.hom.stalkMap x).hom :=
    ConcreteCategory.bijective_of_isIso _
  let : Algebra (Y.presheaf.stalk (ψ.hom.base x)) (X.presheaf.stalk x) :=
    (ψ.hom.stalkMap x).hom.toAlgebra
  rw [mem_associatedPoints_iff, Set.mem_preimage, mem_associatedPoints_iff,
    isAssociatedPoint_pullback_iff ψ.hom G x]
  exact isAssociatedPrimeStacks_baseChange_bijective_iff hbij _

/-- If the stalk maps of `g : X' ⟶ X` are surjective, then `x'` is associated to `g^* F` if and only
if the maximal ideal of `𝒪_{X, g x'}` is associated to `F_{g x'} ⧸ (ker g^♯_{x'}) · F_{g x'}`. -/
theorem isAssociatedPoint_pullback_iff_quotient {X' X : Scheme.{u}} (g : X' ⟶ X)
    [SurjectiveOnStalks g] (F : X.Modules) (x' : X') :
    IsAssociatedPoint ((Scheme.Modules.pullback g).obj F) x' ↔
      IsStrictlyAssociatedPrime (X.presheaf.stalk (g x'))
        ((TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (g x')) ⧸
          (RingHom.ker (g.stalkMap x').hom •
            (⊤ : Submodule (X.presheaf.stalk (g x'))
              (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (g x')))))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (g x'))) := by
  let : Algebra (X.presheaf.stalk (g x')) (X'.presheaf.stalk x') :=
    (g.stalkMap x').hom.toAlgebra
  rw [isAssociatedPoint_pullback_iff g F x']
  exact isAssociatedPrimeStacks_baseChange_surjective_iff (g.stalkMap_surjective x') _

/-! ### The fibre dictionary -/

/-- The kernel of the stalk map of a fibre inclusion is the ideal generated by the maximal ideal
of the base. -/
theorem ker_stalkMap_fiberι_asFiber {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    RingHom.ker ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom =
      Ideal.map (f.stalkMap (f.fiberι (f x) (f.asFiber x))).hom
        (IsLocalRing.maximalIdeal
          (S.presheaf.stalk (f (f.fiberι (f x) (f.asFiber x))))) := by
  obtain ⟨e, he⟩ := AlgebraicGeometry.quotientStalk_bridge f x
  ext b
  rw [RingHom.mem_ker, ← he b, ← map_zero e, e.injective.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The point `f.asFiber x` of the scheme-theoretic fibre of `f : X ⟶ S` over `f x` is associated to
the restriction of an `𝒪_X`-module `F` to that fibre exactly when the maximal ideal of `𝒪_{X, z}` is
an associated prime of `F_z ⧸ 𝔪_{S, f z} · F_z`, for any point `z` of `X` presenting `f.asFiber x`.
-/
theorem isAssociatedPoint_pullback_fiberι_iff' {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (x : X) {z : X} (hz : f.fiberι (f x) (f.asFiber x) = z) :
    IsAssociatedPoint ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x) ↔
      IsStrictlyAssociatedPrime (X.presheaf.stalk z)
        ((TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf z) ⧸
          (Ideal.map (f.stalkMap z).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f z))) •
            (⊤ : Submodule (X.presheaf.stalk z)
              (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf z))))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk z)) := by
  subst hz
  rw [isAssociatedPoint_pullback_iff_quotient (f.fiberι (f x)) F (f.asFiber x),
    ker_stalkMap_fiberι_asFiber f x]

/-- The point `f.asFiber x` of the scheme-theoretic fibre of `f : X ⟶ S` over `f x` is associated to
the restriction of an `𝒪_X`-module `F` to that fibre exactly when the maximal ideal of `𝒪_{X, x}` is
an associated prime of `F_x ⧸ 𝔪_{S, f x} · F_x`. -/
theorem isAssociatedPoint_pullback_fiberι_iff {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (x : X) :
    IsAssociatedPoint ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x) ↔
      IsStrictlyAssociatedPrime (X.presheaf.stalk x)
        ((TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) ⧸
          (Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) •
            (⊤ : Submodule (X.presheaf.stalk x)
              (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x))))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :=
  isAssociatedPoint_pullback_fiberι_iff' f F x (f.fiberι_asFiber x)

end DCAG.Divisors

end
