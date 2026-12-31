/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupChartGeometric.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.LocalizedModule.FreeRankModelIndependence
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.Divisors.StrictTransformChartBaseChange
public import SchemeTheory.Divisors.StrictTransformChartRing
public import SchemeTheory.MoreOnFlatness.Flat.BlowupGeometricallyIntegralFibres
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# Strict transforms on the affine charts of a blowup

Let `f : X ⟶ S` be a morphism from an affine scheme, `F` a quasi-coherent module on `X` and
`a` a section of an ideal `ℐ` over an affine open `U` of `S` that contains the image of `X`.  The
base change of `X` to the chart of the blowup at `a` is the spectrum of `Γ(X, ⊤) ⊗ Γ(S, U)[ℐ(U)/a]`.

## Main results

* `DCAG.Blowup.nonempty_free_sections_chartBaseChange`: the sections of the strict transform of `F`
  over this base change are the quotient of the base change of `Γ(F, ⊤)` by the torsion with respect
  to `a`, stated for freeness after inverting an element.
* `Ideal.isPrime_map_comap_includeRight`: let `A` be a flat `R`-algebra with geometrically integral
  fibres. A prime ideal of an `R`-algebra `T` generates a prime ideal of `A ⊗[R] T` with the same
  contraction to `T`.

## References

* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

universe u

/-! ### The base change of a chart -/

namespace DCAG.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData) (U : S.affineOpens)
  {a : Γ(S, U.1)} [ha : Fact (a ∈ ℐ.ideal U)] {UX : X.Opens}

/-- The isomorphism of `Γ(X, UX) ⊗ Γ(S, U)[ℐ(U)/a]` with the sections over the base change of the
chart is compatible with the projection to the chart. -/
theorem chartBaseChangeSectionAlgEquiv_includeRight (hUXaff : IsAffineOpen UX)
    (hUX : UX ≤ f ⁻¹ᵁ U.1) (t : Blowup (ℐ.ideal U) a) :
    letI : Algebra Γ(S, U.1) Γ(X, UX) := (f.appLE U.1 UX hUX).hom.toAlgebra
    letI : Algebra Γ(X, UX) Γ(Limits.pullback f (blowUpToBase ℐ),
        chartBaseChangeOpen f ℐ U (a := a) UX) :=
      ((pullback.fst f (blowUpToBase ℐ)).appLE UX (chartBaseChangeOpen f ℐ U (a := a) UX)
        (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := UX))).hom.toAlgebra
    chartBaseChangeSectionAlgEquiv f ℐ U hUXaff hUX (Algebra.TensorProduct.includeRight t)
      = ((pullback.snd f (blowUpToBase ℐ)).appLE (blowUpChartImage ℐ U (a := a))
          (chartBaseChangeOpen f ℐ U (a := a) UX)
          (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := UX))).hom
        ((chartSectionRingIsoBlowup ℐ U (a := a)).inv.hom t) := by
  let : Algebra Γ(S, U.1) Γ(X, UX) := (f.appLE U.1 UX hUX).hom.toAlgebra
  let : Algebra Γ(S, U.1) Γ(blowUp ℐ, blowUpChartImage ℐ U (a := a)) :=
    ((blowUpToBase ℐ).appLE U.1 (blowUpChartImage ℐ U (a := a))
      (blowUpChartImage_le_preimage ℐ U (a := a))).hom.toAlgebra
  let : Algebra Γ(X, UX) Γ(Limits.pullback f (blowUpToBase ℐ),
      chartBaseChangeOpen f ℐ U (a := a) UX) :=
    ((pullback.fst f (blowUpToBase ℐ)).appLE UX (chartBaseChangeOpen f ℐ U (a := a) UX)
      (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := UX))).hom.toAlgebra
  let : Algebra Γ(blowUp ℐ, blowUpChartImage ℐ U (a := a))
      Γ(Limits.pullback f (blowUpToBase ℐ), chartBaseChangeOpen f ℐ U (a := a) UX) :=
    ((pullback.snd f (blowUpToBase ℐ)).appLE (blowUpChartImage ℐ U (a := a))
      (chartBaseChangeOpen f ℐ U (a := a) UX)
      (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := UX))).hom.toAlgebra
  simp only [chartBaseChangeSectionAlgEquiv, IsPushout.tensorAlgEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

end DCAG.Blowup

namespace AlgebraicGeometry

/-- Let `g : Y ⟶ X` be an open immersion.  If the restriction of `F` to `Y` is free on a
neighbourhood of `y`, then `F` is free of the same rank on a neighbourhood of `g y`. -/
private theorem exists_restrict_iso_free_of_mem {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    (F : X.Modules) (J : Type u) (y : Y) (W : Y.Opens) (hyW : y ∈ W)
    (e : (F.restrict g).restrict W.ι ≅ SheafOfModules.free.{u} J) :
    ∃ V : X.Opens, g.base y ∈ V ∧
      Nonempty (F.restrict V.ι ≅ SheafOfModules.free.{u} J) := by
  let e₀ := g.isoImage W
  let iso₂ : Scheme.Modules.restrictFunctor e₀.hom ⋙ Scheme.Modules.restrictFunctor e₀.inv ≅
      𝟭 _ :=
    (Scheme.Modules.restrictFunctorComp e₀.inv e₀.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e₀.inv_hom_id ≪≫ Scheme.Modules.restrictFunctorId
  exact ⟨g ''ᵁ W, ⟨y, hyW, rfl⟩, ⟨(iso₂.app (F.restrict (g ''ᵁ W).ι)).symm ≪≫
    (Scheme.Modules.restrictFunctor e₀.inv).mapIso
      ((DCAG.Modules.restrictImageIso g W F).symm ≪≫ e) ≪≫
    (DCAG.Modules.freeRestrictIso e₀.inv J).symm⟩⟩

end AlgebraicGeometry

/-! ### Freeness of a stalk and of the sections -/

namespace DCAG.ModuleStalkSpecialization

/-- If the stalk of a quasi-coherent module at a point of an affine open is free of rank `r`, then
so is the localization of its sections at the corresponding prime ideal. -/
theorem nonempty_linearEquiv_pi_of_basis_stalk {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (r : ℕ)
    (h : letI := stalkModule F x
      Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x))) :
    Nonempty (LocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl Γ(F, U)
      ≃ₗ[Localization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl]
      (Fin r → Localization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)) := by
  let := stalkModule F x
  let := sectionsStalkModule F hx
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  have : IsLocalizedModule.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal (germₗ F hx) :=
    isLocalizedModule_germₗ F hU hx
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    isScalarTower_sectionsStalk F hx
  exact Module.nonempty_linearEquiv_pi_of_isLocalizedModule_of_isLocalization
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (germₗ F hx)
    (LocalizedModule.mkLinearMap _ Γ(F, U)) r ⟨h.some.equivFun⟩

end DCAG.ModuleStalkSpecialization

/-! ### Primes of a base change with geometrically integral fibres -/

/-- Let `A` be a flat `R`-algebra with geometrically integral fibres and `T` an `R`-algebra.  A
prime ideal of `T` generates a prime ideal of `A ⊗[R] T`, whose contraction to `T` is the given
ideal.  See also [EGA, 0 6.5.1]. -/
theorem Ideal.isPrime_map_comap_includeRight {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A]
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber A))
    (T : Type u) [CommRing T] [Algebra R T] (p' : Ideal T) [p'.IsPrime] :
    (Ideal.map (Algebra.TensorProduct.includeRight : T →ₐ[R] A ⊗[R] T) p').IsPrime ∧
      (Ideal.map (Algebra.TensorProduct.includeRight : T →ₐ[R] A ⊗[R] T) p').comap
        (Algebra.TensorProduct.includeRight : T →ₐ[R] A ⊗[R] T) = p' := by
  let : Algebra T (A ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  have hmapI : ∀ J : Ideal T,
      Ideal.map (Algebra.TensorProduct.includeRight : T →ₐ[R] A ⊗[R] T) J
        = Ideal.map (algebraMap T (A ⊗[R] T)) J := fun _ ↦ rfl
  have hcomapI : ∀ J : Ideal (A ⊗[R] T),
      Ideal.comap (Algebra.TensorProduct.includeRight : T →ₐ[R] A ⊗[R] T) J
        = Ideal.comap (algebraMap T (A ⊗[R] T)) J := fun _ ↦ rfl
  rw [hmapI, hcomapI]
  have hflat : Module.Flat T (A ⊗[R] T) :=
    have : Module.Flat T (T ⊗[R] A) := Module.Flat.baseChange R T A
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight R T A).symm.toLinearEquiv
  have hprime : (Ideal.map (algebraMap T (A ⊗[R] T)) p').IsPrime :=
    Ideal.isPrime_map_of_flat_of_isDomain_fiber p' (isDomain_fiber_baseChange hfibre p')
  exact ⟨hprime, comap_map_eq_of_flat_isPrime (algebraMap T (A ⊗[R] T))
    (RingHom.flat_algebraMap_iff.mpr hflat) p' hprime⟩

/-! ### Freeness of a quotient by torsion -/

/-- An isomorphism of `A`-algebras `B ≅ B₀` gives a `B`-linear isomorphism of the quotients of the
base changes of an `A`-module by the torsion with respect to `c ∈ A`. -/
private theorem nonempty_quotient_torsion_linearEquiv
    {A : Type u} [CommRing A] {B B₀ : Type u} [CommRing B] [CommRing B₀]
    [Algebra A B] [Algebra A B₀] (M : Type u) [AddCommGroup M] [Module A M]
    (e : B ≃ₐ[A] B₀) (c : A) :
    let : Algebra B B₀ := (e : B →+* B₀).toAlgebra
    Nonempty (((B ⊗[A] M) ⧸ Submodule.torsion' B (B ⊗[A] M)
        (Submonoid.powers (algebraMap A B c)))
      ≃ₗ[B] ((B₀ ⊗[A] M) ⧸ Submodule.torsion' B₀ (B₀ ⊗[A] M)
        (Submonoid.powers (algebraMap A B₀ c)))) := by
  let : Algebra B B₀ := (e : B →+* B₀).toAlgebra
  have h (x : A) : algebraMap B B₀ (algebraMap A B x) = algebraMap A B₀ x := e.commutes x
  have : IsScalarTower A B B₀ := IsScalarTower.of_algebraMap_eq fun x ↦ (h x).symm
  let ψ : (B ⊗[A] M) ≃ₗ[A] (B₀ ⊗[A] M) :=
    TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A M)
  let ψB : (B ⊗[A] M) ≃ₗ[B] (B₀ ⊗[A] M) := { ψ with
    map_smul' b w := by
      change ψ (b • w) = b • ψ w
      induction w using TensorProduct.inductionOn with
      | tmul x m =>
        rw [TensorProduct.smul_tmul']
        exact congrArg (· ⊗ₜ[A] m) (map_mul e b x)
      | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  refine ⟨(Submodule.Quotient.equiv _ _ ψB ?_).trans (Submodule.Quotient.restrictScalarsEquiv B
    (Submodule.torsion' B₀ (B₀ ⊗[A] M) (Submonoid.powers (algebraMap A B₀ c))))⟩
  exact (Submodule.map_torsion'_powers (algebraMap A B c) ψB).trans (by
    rw [← h c, Submodule.restrictScalars_torsion'_powers_algebraMap B (algebraMap A B c)])

/-- Let `B ≅ B₀` be an isomorphism of `A`-algebras.  If the quotient of the base change of `M` to
`B` by the torsion with respect to `c` is free of rank `r` after inverting `g`, then the same holds
for `B₀` and the image of `g`. -/
private theorem nonempty_free_quotient_torsion_of_algEquiv
    {A : Type u} [CommRing A] {B B₀ : Type u} [CommRing B] [CommRing B₀]
    [Algebra A B] [Algebra A B₀]
    (M : Type u) [AddCommGroup M] [Module A M]
    (eB : B ≃ₐ[A] B₀) (c : A) (r : ℕ) (g : B)
    (h : Nonempty (LocalizedModule (Submonoid.powers g)
        ((B ⊗[A] M) ⧸ Submodule.torsion' B (B ⊗[A] M)
          (Submonoid.powers (algebraMap A B c)))
        ≃ₗ[Localization.Away g] (Fin r → Localization.Away g))) :
    Nonempty (LocalizedModule (Submonoid.powers (eB g))
        ((B₀ ⊗[A] M) ⧸ Submodule.torsion' B₀ (B₀ ⊗[A] M)
          (Submonoid.powers (algebraMap A B₀ c)))
        ≃ₗ[Localization.Away (eB g)] (Fin r → Localization.Away (eB g))) := by
  let : Algebra B B₀ := (eB : B →+* B₀).toAlgebra
  obtain ⟨θ⟩ := nonempty_quotient_torsion_linearEquiv M eB c
  exact Module.nonempty_linearEquiv_pi_localizedModule_away_of_bijective
    (B := B) (C := B₀) eB.bijective θ g r h

/-! ### Freeness on a neighbourhood -/

/-- Let `G` be a quasi-coherent module and `V` an affine open.  If the sections of `G` over `V` are
free of rank `r` after inverting `g`, then `G` is free of rank `r` on a neighbourhood of every point
of `V` at which `g` is invertible. -/
theorem exists_restrict_iso_free_of_basis_away {Z : Scheme.{u}} (G : Z.Modules)
    [G.IsQuasicoherent] {V : Z.Opens} (hV : IsAffineOpen V) (g : Γ(Z, V)) (r : ℕ)
    (y : Spec Γ(Z, V)) (hy : g ∉ y.asIdeal)
    (hfree : Nonempty (LocalizedModule (Submonoid.powers g) Γ(G, V)
      ≃ₗ[Localization.Away g] (Fin r → Localization.Away g))) :
    ∃ W : Z.Opens, hV.fromSpec.base y ∈ W ∧
      Nonempty (G.restrict W.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  have := hV.isOpenImmersion_fromSpec
  have hiso : Nonempty ((AlgebraicGeometry.tilde (R := Γ(Z, V))
      (ModuleCat.of Γ(Z, V) Γ(G, V))).restrict (specBasicOpen Γ(Z, V) g).ι ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin r))) :=
    (AlgebraicGeometry.nonempty_tilde_restrict_basicOpen_iso_free_fin_iff_basis Γ(Z, V) Γ(G, V) g
      r).mpr
      ⟨Module.Basis.ofEquivFun hfree.some⟩
  exact exists_restrict_iso_free_of_mem hV.fromSpec G (ULift.{u} (Fin r)) y
    (specBasicOpen Γ(Z, V) g) hy
    ((Scheme.Modules.restrictFunctor (specBasicOpen Γ(Z, V) g).ι).mapIso
      (DCAG.Modules.tildeIsoRestrictFromSpec G hV).symm ≪≫ hiso.some)

/-! ### The sections of the strict transform on the base change of a chart -/

namespace DCAG.Blowup

/-- If the quotient of the base change of `Γ(F, ⊤)` to `Γ(X, ⊤) ⊗ Γ(S, U)[ℐ(U)/a]` by the torsion
with respect to `a` is free of rank `r` after inverting `g`, then so are the sections of the strict
transform of `F` over the base change of the chart after inverting the image of `g`. -/
theorem nonempty_free_sections_chartBaseChange {S X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] (ℐ : S.IdealSheafData)
    (U : S.affineOpens) {a : Γ(S, U.1)} [Fact (a ∈ ℐ.ideal U)]
    (hUX : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U.1) (r : ℕ) :
    letI : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 (⊤ : X.Opens) hUX).hom.toAlgebra
    ∀ g : Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a,
      Nonempty (LocalizedModule (Submonoid.powers g)
          (((Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a) ⊗[Γ(X, ⊤)] Γ(F, ⊤)) ⧸
            Submodule.torsion' (Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a)
              ((Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a) ⊗[Γ(X, ⊤)] Γ(F, ⊤))
              (Submonoid.powers (algebraMap Γ(X, ⊤)
                (Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a)
                (algebraMap Γ(S, U.1) Γ(X, ⊤) a))))
          ≃ₗ[Localization.Away g] (Fin r → Localization.Away g)) →
      Nonempty (LocalizedModule (Submonoid.powers
            (chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX g))
          Γ(DCAG.StrictTransform.sheaf f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F,
            chartBaseChangeOpen f ℐ U (a := a) (⊤ : X.Opens))
          ≃ₗ[Localization.Away (chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX g)]
          (Fin r → Localization.Away
            (chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX g))) := by
  let : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 (⊤ : X.Opens) hUX).hom.toAlgebra
  intro g hfree
  let : Algebra Γ(X, ⊤) Γ(Limits.pullback f (blowUpToBase ℐ),
      chartBaseChangeOpen f ℐ U (a := a) (⊤ : X.Opens)) :=
    ((Limits.pullback.fst f (blowUpToBase ℐ)).appLE (⊤ : X.Opens)
      (chartBaseChangeOpen f ℐ U (a := a) (⊤ : X.Opens))
      (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a)
        (UX := (⊤ : X.Opens)))).hom.toAlgebra
  exact Module.nonempty_linearEquiv_pi_localizedModule_away_of_bijective
    (B := Γ(Limits.pullback f (blowUpToBase ℐ), chartBaseChangeOpen f ℐ U (a := a) (⊤ : X.Opens)))
    Function.bijective_id
    (DCAG.StrictTransform.sectionsSheafEquivQuotientTorsionBaseChange f
      (blowUpToBase ℐ) (exceptionalIdeal ℐ) F (isAffineOpen_top X)
      ⟨chartBaseChangeOpen f ℐ U (a := a) (⊤ : X.Opens),
        isAffineOpen_chartBaseChangeOpen f ℐ U (isAffineOpen_top X) hUX⟩
      (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := (⊤ : X.Opens)))
      (algebraMap Γ(X, ⊤) _ (algebraMap Γ(S, U.1) Γ(X, ⊤) a))
      (ideal_comap_exceptionalIdeal_chartBaseChangeOpen f ℐ U (isAffineOpen_top X) hUX))
    (chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX g) r
    (nonempty_free_quotient_torsion_of_algEquiv Γ(F, ⊤)
      (chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX)
      (algebraMap Γ(S, U.1) Γ(X, ⊤) a) r g hfree)

end DCAG.Blowup
