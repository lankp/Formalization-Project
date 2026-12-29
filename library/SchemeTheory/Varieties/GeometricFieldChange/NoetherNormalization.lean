/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricFieldChange/NoetherNormalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Finiteness.Basic
public import Preliminaries.Tags.StacksAttribute
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient
import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
import SchemeTheory.MoreOnMorphisms.FibreStalk
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Topology.Dimension.Krull
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import SchemeTheory.MorphismsOfSchemes.Etale.Defs
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.Unramified.Basic
import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RingHom.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.Ideal.IdempotentFG
import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.StandardSmooth
import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
import Preliminaries.CommutativeAlgebra.Separable.PerfectField
import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
import Preliminaries.CommutativeAlgebra.Syntomic.Defs
import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
import Preliminaries.CommutativeAlgebra.Separable.Defs
import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Locus
import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
import Mathlib.RingTheory.Etale.Kaehler
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Preliminaries.CommutativeAlgebra.NoetherNormalization
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFinite
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
import Preliminaries.CommutativeAlgebra.Unramified.Properties

/-!
# Variants of Noether normalization

A morphism locally of finite type factors, near a point of its source at which the fibre has
dimension `d`, through relative affine `d`-space over any affine open neighbourhood of the
image point, by a quasi-finite morphism. For a finite type morphism of affine schemes there is
a global factorization through relative affine `d`-space whose restriction to the chosen fibre
is finite.
If instead `r` is the dimension of the relative cotangent space at the point, the morphism
factors near that point through relative affine `(r + 1)`-space by an immersion, and through a
scheme smooth of relative dimension `r` by a closed immersion.

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.exists_affineOpen_quasiFinite_affineSpace_factorization`: the local
  quasi-finite factorization near a point.

## Implementation notes

Affine `d`-space is indexed by `ULift (Fin d)`, placing the coordinate type in the universe of
the schemes. In the first result, the equality of composites into `S` together with the
containment of the chosen open in the inverse image of `V` expresses the factorization over
`V`, and quasi-finiteness is spelled out as local finite type, local quasi-finiteness and
quasi-compactness. In the second, the induced morphism of fibres is specified by its two
projections, which characterize the canonical map between the pullbacks defining them.

The integer `r` of the unramified factorization is the dimension over `κ(x)` of
`DCAG.SmoothAtJacobian.relativeCotangentSpace`, the residue-field fibre at `x` of the stalk of
the sheaf of relative differentials. Its finiteness comes from [Stacks, Tag 01V2] read at a
point, which is `DCAG.RelativeDifferentialStalkMap.finite_relativeDifferentialStalk`: the
sheaf-level finite type statement does not give it directly, since finite type of a
quasi-coherent module is detected on affine charts and carries no stalkwise consequence on its
own, so the route to the stalk is through that point-local form and then base change to `κ(x)`.
The source's two further descriptions of `r` are the fibre computed on the scheme-theoretic
fibre through `x`, identified with the first by [Stacks, Tag 01V9], and the relative tangent
space, identified with the first by [Stacks, Tag 0B2D] together with the fact that the dimension
of a dual equals the dimension of the space.

The coordinates of the factorization are produced at the level of rings. The differentials of
the local ring at `x` over `Γ(S, ⊤)` are a localization of those of `Γ(X, ⊤)`, so they are
spanned by the differentials of global sections; `r` of those span the residue-field fibre, and
the morphism to affine `r`-space they define through
`AlgebraicGeometry.AffineSpace.homOfVector` has `Ω` relative to affine space with vanishing
fibre at `x`, hence vanishing stalk by Nakayama, hence is unramified at `x` on a principal open
by [Stacks, Tag 00UV] (6).

Tag 0CBL takes `r` to be all three of the dimensions of Tag 0CBK; the two theorems for it here
assume only the first of those equalities, the other two being
`AlgebraicGeometry.finrank_relativeCotangentSpace_eq_fiberRelativeCotangentSpace` and
`AlgebraicGeometry.finrank_relativeCotangentSpace_eq_finrank_dottedTangentArrow` above. The
proof follows the source. A local form of Tag 0CBK gives, on an affine neighbourhood of the
point lying over the chosen affine open `V` of the base, a morphism to relative affine `r`-space
over `V` unramified at the point; the dimension `r` does not change under that restriction
because it and the restricted morphism are read on the same affine chart, which is
`finrank_relativeCotangentSpace_resLE`. Tag 0CBJ then presents a smaller affine neighbourhood as
a locally closed subscheme of the affine line over affine `r`-space, and that affine line is
affine `(r + 1)`-space over `V`, which is `affineSpaceSuccIso`. The neighbourhood produced is an
open of the chart rather than of the source, and is carried back by
`AlgebraicGeometry.Scheme.Hom.isoImage`. For the second clause the target of the immersion is
shrunk by `AlgebraicGeometry.Scheme.Hom.liftCoborder`, which makes it a closed immersion into an
open subscheme; an open subscheme of a scheme smooth of relative dimension `r` over `V` is still
smooth of relative dimension `r` over `V`.

## References

* [Stacks Project, Tag 0CBH](https://stacks.math.columbia.edu/tag/0CBH)
* [Stacks Project, Tag 0CBI](https://stacks.math.columbia.edu/tag/0CBI)
* [Stacks Project, Tag 0CBJ](https://stacks.math.columbia.edu/tag/0CBJ)
* [Stacks Project, Tag 0CBK](https://stacks.math.columbia.edu/tag/0CBK)
* [Stacks Project, Tag 0CBL](https://stacks.math.columbia.edu/tag/0CBL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u

namespace AlgebraicGeometry

private theorem relativeDimensionAt_eq_of_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] :
    Algebra.relativeDimensionAt R q =
      _root_.relativeDimensionAt R S
        (PrimeSpectrum.comap (algebraMap R S) (⟨q, ‹_›⟩ : PrimeSpectrum S)).asIdeal
        (PrimeSpectrum.preimageHomeomorphFiber R S _ ⟨⟨q, ‹_›⟩, rfl⟩) := by
  rw [_root_.relativeDimensionAt, krullDimAt_eq_topologicalKrullDimAt,
    ← topologicalKrullDimAt_eq_of_homeomorph, Algebra.relativeDimensionAt]

private theorem comap_fiberMap_preimageHomeomorphFiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime] :
    PrimeSpectrum.comap
        (_root_.fiberMap R S
          (PrimeSpectrum.comap (algebraMap R S) (⟨q, ‹_›⟩ : PrimeSpectrum S)).asIdeal)
        (PrimeSpectrum.preimageHomeomorphFiber R S _ ⟨⟨q, ‹_›⟩, rfl⟩) = ⟨q, ‹_›⟩ := by
  let p : PrimeSpectrum R :=
    PrimeSpectrum.comap (algebraMap R S) (⟨q, ‹_›⟩ : PrimeSpectrum S)
  let e := PrimeSpectrum.preimageHomeomorphFiber R S p
  let x : ↥(PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p}) := ⟨⟨q, ‹_›⟩, rfl⟩
  have key : ((e.symm (e x) : ↥(PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p})) :
      PrimeSpectrum S) = PrimeSpectrum.comap (_root_.fiberMap R S p.asIdeal) (e x) := rfl
  rw [← key, e.symm_apply_apply]

/-- Relative Noether normalization on an affine neighbourhood of a point. -/
@[stacks 0CBH, ega "IV 13.3.1.1" "quasi-finite factoriz."]
theorem exists_affineOpen_quasiFinite_affineSpace_factorization
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (x : X) (V : S.affineOpens) (hxV : f x ∈ V.1) (d : ℕ)
    (hd : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (d : WithBot ℕ∞)) :
    ∃ (U : X.affineOpens) (_hxU : x ∈ U.1)
      (_hUV : U.1 ≤ f ⁻¹ᵁ V.1)
      (π : U.1.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) V.1.toScheme),
      (π ≫ (AffineSpace.over (ULift.{u} (Fin d)) V.1.toScheme).hom ≫ V.1.ι =
        U.1.ι ≫ f) ∧
      ((LocallyOfFiniteType π ∧ QuasiCompact π) ∧ LocallyQuasiFinite π) := by
  classical
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      hxV (f ⁻¹ᵁ V.1).isOpen
  let W : X.affineOpens := ⟨W₀, hW₀⟩
  let R := Γ(S, V.1)
  let A := Γ(X, W.1)
  let F := f.appLE V.1 W.1 hWV
  let : Algebra R A := F.hom.toAlgebra
  have hft : F.hom.FiniteType := f.finiteType_appLE V.2 W.2 hWV
  let : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp hft
  let q : PrimeSpectrum A := W.2.primeIdealOf ⟨x, hxW⟩
  let p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R A) q
  let qbar : PrimeSpectrum (p.asIdeal.Fiber A) :=
    PrimeSpectrum.preimageHomeomorphFiber R A p ⟨q, rfl⟩
  let : p.asIdeal.IsPrime := p.isPrime
  have hdim_chart : Algebra.relativeDimensionAt R q.asIdeal = (d : WithBot ℕ∞) := by
    rwa [← fiberDimensionAt_eq_relativeDimensionAt_chart f V W hWV x hxW]
  have hdim : _root_.relativeDimensionAt R A p.asIdeal qbar =
      ((d : ℕ∞) : WithBot ℕ∞) := by
    rw [← relativeDimensionAt_eq_of_fiber (R := R) (S := A) q.asIdeal, hdim_chart]
    norm_cast
  obtain ⟨g, hg, φ, hφ, hφft, hφqf⟩ :=
    quasiFinite_over_polynomial_of_relativeDimension R A q p.asIdeal qbar
      (comap_fiberMap_preimageHomeomorphFiber q.asIdeal) d hdim
  let U : X.affineOpens := ⟨X.basicOpen g, W.2.basicOpen g⟩
  have hUaff : IsAffineOpen U.1 := U.2
  have hVaff : IsAffineOpen V.1 := V.2
  have hWU : U.1 ≤ W.1 := X.basicOpen_le g
  have hUV : U.1 ≤ f ⁻¹ᵁ V.1 := hWU.trans hWV
  have hxU : x ∈ U.1 := by
    change x ∈ X.basicOpen g
    have hqx : W.2.fromSpec q = x := W.2.fromSpec_primeIdealOf ⟨x, hxW⟩
    rw [← hqx]
    change q ∈ W.2.fromSpec ⁻¹ᵁ X.basicOpen g
    rw [W.2.fromSpec_preimage_basicOpen]
    change g ∉ q.asIdeal
    exact hg
  let B := Γ(X, U.1)
  let ρ := f.appLE V.1 U.1 hUV
  let : Algebra R B := ρ.hom.toAlgebra
  have hrestring : F ≫ X.presheaf.map (homOfLE hWU).op = ρ := by
    simpa [F, ρ] using Scheme.Hom.appLE_map f hWV (homOfLE hWU).op
  let : IsLocalization.Away g B := W.2.isLocalization_basicOpen g
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => by
    change ρ.hom r = (X.presheaf.map (homOfLE hWU).op).hom (F.hom r)
    exact congrArg (fun k : CommRingCat.Hom R B => k.hom r) hrestring.symm
  let e : Localization.Away g ≃ₐ[A] B :=
    IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) B
  let ren : MvPolynomial (ULift.{u} (Fin d)) R ≃ₐ[R] MvPolynomial (Fin d) R :=
    MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d)
  let φ' : MvPolynomial (ULift.{u} (Fin d)) R →+* Localization.Away g :=
    φ.comp ren.toRingHom
  have hφ'ft : φ'.FiniteType :=
    hφft.comp (RingHom.FiniteType.of_surjective _ ren.surjective)
  have hφ'qf : φ'.QuasiFinite :=
    hφqf.comp (RingHom.QuasiFinite.of_finite ren.toRingEquiv.finite)
  let θ : MvPolynomial (ULift.{u} (Fin d)) R →+* B := e.toRingHom.comp φ'
  have hθft : θ.FiniteType :=
    (RingHom.FiniteType.of_surjective e.toRingHom e.surjective).comp hφ'ft
  have hθqf : θ.QuasiFinite :=
    (RingHom.QuasiFinite.of_finite e.toRingEquiv.finite).comp hφ'qf
  let : IsScalarTower R A (Localization.Away g) := inferInstance
  have hbase : θ.comp (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} (Fin d)) R) = ρ.hom := by
    ext r
    change e (φ (ren (MvPolynomial.C r))) = ρ.hom r
    have hrenC : ren (MvPolynomial.C r) = MvPolynomial.C r := by
      change ren (algebraMap R (MvPolynomial (ULift.{u} (Fin d)) R) r) = _
      exact ren.commutes r
    rw [hrenC, show φ (MvPolynomial.C r) = algebraMap R (Localization.Away g) r from
      RingHom.congr_fun hφ r]
    change e (algebraMap R (Localization.Away g) r) = algebraMap R B r
    rw [IsScalarTower.algebraMap_apply R A (Localization.Away g), e.commutes]
    exact (IsScalarTower.algebraMap_apply R A B r).symm
  let m := Spec.map (CommRingCat.ofHom θ)
  have hmft : LocallyOfFiniteType m :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hθft
  have hmqf : LocallyQuasiFinite m :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr hθqf
  have hmqc : QuasiCompact m := by
    let : IsAffineHom m := inferInstance
    infer_instance
  let mapIso : AffineSpace (ULift.{u} (Fin d)) (Spec R) ≅
      AffineSpace (ULift.{u} (Fin d)) V.1.toScheme := {
    hom := AffineSpace.map (ULift.{u} (Fin d)) hVaff.isoSpec.inv
    inv := AffineSpace.map (ULift.{u} (Fin d)) hVaff.isoSpec.hom
    hom_inv_id := by
      rw [← AffineSpace.map_comp, hVaff.isoSpec.inv_hom_id, AffineSpace.map_id]
    inv_hom_id := by
      rw [← AffineSpace.map_comp, hVaff.isoSpec.hom_inv_id, AffineSpace.map_id]
  }
  let targetIso : Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin d)) R)) ≅
      AffineSpace (ULift.{u} (Fin d)) V.1.toScheme :=
    (AffineSpace.SpecIso (ULift.{u} (Fin d)) R).symm ≪≫ mapIso
  let π : U.1.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) V.1.toScheme :=
    hUaff.isoSpec.hom ≫ m ≫ targetIso.hom
  have htarget : targetIso.hom ≫
      (AffineSpace.over (ULift.{u} (Fin d)) V.1.toScheme).hom ≫ V.1.ι =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} (Fin d)) R)) ≫ hVaff.fromSpec := by
    change (AffineSpace.SpecIso (ULift.{u} (Fin d)) R).inv ≫
        (AffineSpace.map (ULift.{u} (Fin d)) hVaff.isoSpec.inv ≫
          (𝔸(ULift.{u} (Fin d); V.1.toScheme) ↘ V.1.toScheme)) ≫ V.1.ι = _
    simp only [Category.assoc, AffineSpace.map_over_assoc,
      AffineSpace.SpecIso_inv_over_assoc, hVaff.isoSpec_inv_ι]
  have hmaps : m ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} (Fin d)) R)) = Spec.map ρ := by
    dsimp [m]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hbase]
    rfl
  have hUincl : hUaff.isoSpec.hom ≫ hUaff.fromSpec = U.1.ι := by
    rw [IsAffineOpen.fromSpec, ← Category.assoc, hUaff.isoSpec.hom_inv_id,
      Category.id_comp]
  have hfactor : π ≫
      (AffineSpace.over (ULift.{u} (Fin d)) V.1.toScheme).hom ≫ V.1.ι =
      U.1.ι ≫ f := by
    simp only [π, Category.assoc, htarget]
    rw [← Category.assoc m (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} (Fin d)) R))) hVaff.fromSpec,
      hmaps, IsAffineOpen.SpecMap_appLE_fromSpec f hVaff hUaff hUV,
      ← Category.assoc, hUincl]
  exact ⟨U, hxU, hUV, π, hfactor, ⟨⟨by dsimp [π]; infer_instance,
    by dsimp [π]; infer_instance⟩, by dsimp [π]; infer_instance⟩⟩

/-! ### Factoring through affine space by a morphism unramified at a point -/

section UnramifiedFactorization

open scoped TensorProduct

open DCAG.RelativeDifferentialStalkMap (algebraStalkMap
  relativeDifferentialsStalkKaehlerEquiv)

/-- `κ(x)` as an algebra over the local ring at `x`, through the residue map. This is the
action over which `DCAG.SmoothAtJacobian.relativeCotangentSpace` is formed. -/
private noncomputable abbrev residueMapAlgebra {X : Scheme.{u}} (x : X) :
    Algebra (X.presheaf.stalk x) (X.residueField x) :=
  (X.residue x).hom.toAlgebra

attribute [local instance] residueMapAlgebra

/-- Scalars from the local ring at `x` act on `κ(x)` through `κ(x)` itself. -/
private noncomputable abbrev residueMapTower {X : Scheme.{u}} (x : X) :
    IsScalarTower (X.presheaf.stalk x) (X.residueField x) (X.residueField x) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

end UnramifiedFactorization

end AlgebraicGeometry

end
