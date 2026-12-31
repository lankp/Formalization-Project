/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EtaleLocalization/FiniteFlatPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.Basic
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.FlatPullback
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen

/-!
# Weakly associated points and finite flat morphisms

Let $g : T → S$ be finite and flat and let $G$ be a quasi-coherent $\mathcal O_S$-module. A point
$t$ of $T$ is weakly associated to $g^*G$ if and only if $g(t)$ is weakly associated to $G$.

## Main results

* `AlgebraicGeometry.isWeaklyAssociatedPoint_pullback_iff_of_finite_flat`

## References

* [Stacks Project, Tag 05FN](https://stacks.math.columbia.edu/tag/05FN)
-/

@[expose] public section

open CategoryTheory
open TensorProduct
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

/-- Let `B` be a finite flat `A`-algebra. A prime of `A` weakly associated to `B ⊗[A] M` is weakly
associated to `M`. -/
private theorem weaklyAssociatedPrime_of_finiteFlat_tensorProduct
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A B] [Module.Flat A B]
    {p : Ideal A} [p.IsPrime]
    (h : IsWeaklyAssociatedPrime A (B ⊗[A] M) p) : IsWeaklyAssociatedPrime A M p := by
  let R := Localization.AtPrime p
  let S := p.primeCompl
  have : Module.Free R (LocalizedModule S B) := Module.free_of_flat_of_isLocalRing
  have hloc := (isWeaklyAssociatedPrime_iff_localization p).mp h
  let e₀ : LocalizedModule S (B ⊗[A] M) ≃ₗ[R] R ⊗[A] (B ⊗[A] M) :=
    LocalizedModule.equivTensorProduct S (B ⊗[A] M)
  let e₁ : R ⊗[A] (B ⊗[A] M) ≃ₗ[R] (R ⊗[A] B) ⊗[R] (R ⊗[A] M) :=
    AlgebraTensorModule.distribBaseChange A R B M
  let eB : LocalizedModule S B ≃ₗ[R] R ⊗[A] B := LocalizedModule.equivTensorProduct S B
  let eM : LocalizedModule S M ≃ₗ[R] R ⊗[A] M := LocalizedModule.equivTensorProduct S M
  let e : LocalizedModule S (B ⊗[A] M) ≃ₗ[R]
      LocalizedModule S B ⊗[R] LocalizedModule S M :=
    e₀.trans (e₁.trans (TensorProduct.congr eB.symm eM.symm))
  have hlocal : IsWeaklyAssociatedPrime R
      (LocalizedModule S B ⊗[R] LocalizedModule S M) (IsLocalRing.maximalIdeal R) := by
    have hloc' : IsWeaklyAssociatedPrime R (LocalizedModule S (B ⊗[A] M))
        (IsLocalRing.maximalIdeal R) := hloc
    exact Module.weaklyAssociatedPrimes_subset_of_injective
      (f := e.toLinearMap) e.injective hloc'
  exact (isWeaklyAssociatedPrime_iff_localization p).mpr
    (IsWeaklyAssociatedPrime.of_tensorProduct_free (R := R)
      (M := LocalizedModule S M) (P := LocalizedModule S B) hlocal)

/-- Every point of the source of a finite morphism is a generic point of its fibre. -/
private theorem asFiber_mem_genericPoints_of_finite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (x : X) : f.asFiber x ∈ genericPoints (f.fiber (f x)) := by
  let Z := f.fiber (f x)
  let y : Z := f.asFiber x
  have : DiscreteTopology Z := inferInstance
  have hcomp : irreducibleComponent y = {y} := by
    obtain ⟨z, hz⟩ :=
      (isIrreducible_iff_singleton (S := irreducibleComponent y)).mp
        isIrreducible_irreducibleComponent
    have hy : y ∈ ({z} : Set Z) := by
      simpa [hz] using (mem_irreducibleComponent (x := y))
    have : y = z := Set.mem_singleton_iff.mp hy
    simpa [this] using hz
  rw [genericPoints]
  change closure ({y} : Set Z) ∈ irreducibleComponents Z
  rw [show closure ({y} : Set Z) = {y} by simp, ← hcomp]
  exact irreducibleComponent_mem_irreducibleComponents y

/-- A point is weakly associated to the inverse image along `f ≫ g` if and only if it is weakly
associated to the inverse image along `f` of the inverse image along `g`. -/
private theorem isWeaklyAssociatedPoint_pullback_comp_iff {X Y Z : Scheme.{u}}
    {h : X ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} (hfg : h = f ≫ g) (G : Z.Modules) (x : X) :
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback h).obj G) x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj G)) x := by
  subst hfg
  exact (isWeaklyAssociatedPoint_iff_of_iso ((Scheme.Modules.pullbackComp f g).app G) x).symm

/-- Let `φ : R → S` be finite and flat. The contraction of a prime weakly associated to `S ⊗[R] M`
  is
weakly associated to `M`. -/
private theorem comap_isWeaklyAssociatedPrime_of_iso_extendScalars {R S : Type u} [CommRing R]
    [CommRing S] (φ : R →+* S) (hfin : φ.Finite) (hflat : φ.Flat) {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (e : N ≅ (ModuleCat.extendScalars φ).obj M) {q : Ideal S} [q.IsPrime]
    (h : IsWeaklyAssociatedPrime S N q) : IsWeaklyAssociatedPrime R M (q.comap φ) := by
  algebraize [φ]
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  let e' := (ModuleCat.restrictScalars φ).mapIso e
  have hT : IsWeaklyAssociatedPrime R (S ⊗[R] M) (q.comap φ) := by
    change IsWeaklyAssociatedPrime R
      ((ModuleCat.restrictScalars φ).obj ((ModuleCat.extendScalars φ).obj M)) _
    exact Module.weaklyAssociatedPrimes_subset_of_injective (f := e'.hom.hom)
      e'.toLinearEquiv.injective
      (comap_isWeaklyAssociatedPrime_of_finite (R := R) (S := S) (M := N) inferInstance q h)
  exact weaklyAssociatedPrime_of_finiteFlat_tensorProduct (A := R) (B := S) (M := M) hT

/-- The image of a point weakly associated to the inverse image of a quasi-coherent module along a
finite flat morphism of spectra is weakly associated to the module. -/
private theorem specPullback_reverse
    (R S : Type u) [CommRing R] [CommRing S] (φ : R →+* S)
    (hfin : φ.Finite) (hflat : φ.Flat)
    (G : (Spec (.of R)).Modules) [G.IsQuasicoherent] (x : Spec (.of S))
    (hx : DCAG.Divisors.IsWeaklyAssociatedPoint
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj G) x) :
    DCAG.Divisors.IsWeaklyAssociatedPoint G ((Spec.map (CommRingCat.ofHom φ)).base x) := by
  have : x.asIdeal.IsPrime := x.isPrime
  have : ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj G).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback _ G inferInstance
  exact (isWeaklyAssociatedPoint_Spec_iff R G _).mpr
    (comap_isWeaklyAssociatedPrime_of_iso_extendScalars φ hfin hflat
      (specPullbackSectionsIso (.of R) (.of S) (CommRingCat.ofHom φ) G)
      ((isWeaklyAssociatedPoint_Spec_iff S _ x).mp hx))

/-- The image of a point weakly associated to the inverse image of a quasi-coherent module along a
finite flat morphism of affine schemes is weakly associated to the module. -/
private theorem finiteFlat_affine_pullback_reverse
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (h : X ⟶ Y) [IsFinite h] [Flat h]
    (G : Y.Modules) [G.IsQuasicoherent] (x : X) :
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback h).obj G) x →
      DCAG.Divisors.IsWeaklyAssociatedPoint G (h.base x) := by
  let R := Γ(Y, ⊤)
  let S := Γ(X, ⊤)
  let φ : R →+* S := h.appTop.hom
  let hSpec : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  let jX : X ⟶ Spec (.of S) := X.isoSpec.hom
  let jYinv : Spec (.of R) ⟶ Y := Y.isoSpec.inv
  let k : Spec (.of S) ⟶ Y := hSpec ≫ jYinv
  let G' := (Scheme.Modules.pullback jYinv).obj G
  let x' : Spec (.of S) := jX.base x
  have hfin : φ.Finite := h.finite_appTop
  have hflat : φ.Flat := (HasRingHomProperty.iff_of_isAffine (P := @Flat)).1 inferInstance
  have : G'.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback jYinv G
  have hh : h = jX ≫ k := by
    simpa [jX, hSpec, k, jYinv, φ] using
      (Scheme.isoSpec_hom_naturality_assoc h Y.isoSpec.inv).symm
  have hxcomp : h.base x = jYinv.base (hSpec.base x') := by
    simpa [x', jX, k] using congrArg (fun q : X ⟶ Y => q.base x) hh
  intro hx
  have hx1 := (isWeaklyAssociatedPoint_pullback_comp_iff hh G x).mp hx
  have hx2 : DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback k).obj G) x' :=
    (isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion jX _ x).mp hx1
  have hx3 : DCAG.Divisors.IsWeaklyAssociatedPoint
      ((Scheme.Modules.pullback hSpec).obj G') x' :=
    (isWeaklyAssociatedPoint_pullback_comp_iff (h := k) rfl G x').mp hx2
  rw [hxcomp]
  exact (isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion jYinv G (hSpec.base x')).mp
    (specPullback_reverse R S φ hfin hflat G' x' hx3)

/-- The image of a point weakly associated to the inverse image of a quasi-coherent module along a
finite flat morphism is weakly associated to the module. -/
private theorem finiteFlat_pullback_reverse
    {T S : Scheme.{u}} (g : T ⟶ S) [IsFinite g] [Flat g]
    (G : S.Modules) [G.IsQuasicoherent] (t : T)
    (ht : DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback g).obj G) t) :
    DCAG.Divisors.IsWeaklyAssociatedPoint G (g.base t) := by
  obtain ⟨V, hV, htV, _⟩ := exists_isAffineOpen_mem_and_subset
    (show g.base t ∈ (⊤ : S.Opens) from trivial)
  have : IsAffine (g ⁻¹ᵁ V) := hV.preimage g
  have : IsAffine V := hV
  let y : ↥(g ⁻¹ᵁ V) := ⟨t, htV⟩
  have : ((Scheme.Modules.pullback V.ι).obj G).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback V.ι G
  have hy : (g ⁻¹ᵁ V).ι ≫ g = (g ∣_ V) ≫ V.ι := (morphismRestrict_ι g V).symm
  have h : DCAG.Divisors.IsWeaklyAssociatedPoint G (V.ι.base ((g ∣_ V).base y)) :=
    (isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion V.ι G _).mp
      (finiteFlat_affine_pullback_reverse (g ∣_ V) _ y
        ((isWeaklyAssociatedPoint_pullback_comp_iff hy G y).mp
          ((isWeaklyAssociatedPoint_pullback_comp_iff (rfl : (g ⁻¹ᵁ V).ι ≫ g = _) G y).mpr
            ((isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion (g ⁻¹ᵁ V).ι _ y).mpr ht))))
  exact (congrArg (fun q : (g ⁻¹ᵁ V).toScheme ⟶ S ↦ q.base y) hy).symm ▸ h

/-- Let `g : T ⟶ S` be finite and flat. A point `t` is weakly associated to the inverse image of a
quasi-coherent module if and only if `g t` is weakly associated to the module. -/
@[stacks 05FN]
lemma isWeaklyAssociatedPoint_pullback_iff_of_finite_flat
    {T S : Scheme.{u}} (g : T ⟶ S) [IsFinite g] [Flat g]
    (G : S.Modules) [G.IsQuasicoherent] (t : T) :
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback g).obj G) t ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G (g.base t) :=
  ⟨finiteFlat_pullback_reverse g G t, fun hs =>
    isWeaklyAssociatedPoint_pullback_of_isGenericPoint_fiber
      (f := g) (G := G) (x := t) ((Flat.iff_flat_stalkMap g).1 inferInstance t)
      (asFiber_mem_genericPoints_of_finite g t) hs⟩

end AlgebraicGeometry

end
