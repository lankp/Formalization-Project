/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentModules
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedDirectSums
import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.EpiGlue

/-!
# The unit of the derived restriction to a divisor

## Main results

* `DCAG.Duality.exists_distinguished_unit_of_shortExact`: for a closed immersion
  $i \colon V \to P$ with ideal $I$ the triangle $I \to \mathcal{O}_P \to i_*\mathcal{O}_V$, in
  which the second morphism is the unit of the adjunction of $\mathbf{L}i^*$ and $i_*$.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated

universe u

namespace DCAG.Duality

open DCAG.Duality.DerivedPushforward

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

variable {P V : Scheme.{u}} (i : V ⟶ P) [IsClosedImmersion i]

/-- A morphism of modules is an epimorphism if its derived direct image under a closed immersion is
one on the zeroth cohomology. -/
private theorem epi_of_epi_homology_pushforward {M N : V.Modules} (t : M ⟶ N)
    (h : Epi ((DerivedCategory.homologyFunctor P.Modules 0).map ((derivedPushforward i).map
      ((DerivedCategory.singleFunctor V.Modules 0).map t)))) : Epi t := by
  have e := singleCompDerivedPushforwardHomologyIso i 0 0 0 (by simp) ≪≫
    (Scheme.Modules.pushforward i).rightDerivedZeroIsoSelf
  have : Epi ((Scheme.Modules.pushforward i).map t) :=
    ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk t))).mp h
  exact (Scheme.Modules.pushforward i).epi_of_epi_map this

/-- A morphism of complexes with quasi-coherent cohomology with a fibre in degree zero is an
epimorphism on the zeroth cohomology. -/
private theorem epi_homology_of_distinguished {I : P.Modules} [I.IsQuasicoherent]
    {B F : quasiCoherentDerivedCategory P} {f : singleQuasiCoherentDegreeZero I ⟶ B} {g : B ⟶ F}
    {d : F ⟶ (singleQuasiCoherentDegreeZero I)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g d ∈ distTriang (quasiCoherentDerivedCategory P)) :
    Epi ((DerivedCategory.homologyFunctor P.Modules 0).map g.hom) := by
  let ι := ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := P.Modules)
    (SheafOfModules.isQuasicoherent P.ringCatSheaf))
  have h := (DerivedCategory.homologyFunctor P.Modules 0).map_distinguished_exact _
    (rot_of_distTriang _ (ι.map_distinguished _ hT))
  refine h.epi_f (IsZero.eq_of_tgt ?_ _ _)
  refine IsZero.of_iso (DerivedCategory.isZero_of_isLE
    ((DerivedCategory.singleFunctor P.Modules 0).obj I) 0 1 (by simp)) ?_
  exact ((DerivedCategory.homologyFunctor P.Modules 0).shiftIso (1 : ℤ) 0 1 (by simp)).app
    ((DerivedCategory.singleFunctor P.Modules 0).obj I)

/-- Let `t` be the endomorphism of `M` that corresponds to an endomorphism `s` of `Li^*𝒪_P ≅ M`. If
`s`, after the unit `𝒪_P ⟶ Ri_*Li^*𝒪_P`, is surjective on `H⁰`, then `t` is surjective. -/
private theorem epi_of_epi_homology_unit_comp [CompactSpace P] {M : V.Modules} [M.IsQuasicoherent]
    {s : (Lp i).obj (𝟙_ (quasiCoherentDerivedCategory P)) ⟶ (Lp i).obj (𝟙_ _)}
    (u : (Lp i).obj (𝟙_ _) ≅ singleQuasiCoherentDegreeZero M) {t : M ⟶ M}
    (ht : u.inv ≫ s ≫ u.hom = quasiCoherentSingleMap t)
    (hs : Epi ((DerivedCategory.homologyFunctor P.Modules 0).map
      ((adjQ i).unit.app (𝟙_ _) ≫ (Rp i).map s).hom)) : Epi t := by
  refine epi_of_epi_homology_pushforward i t ?_
  have h₁ : ((adjQ i).unit.app _ ≫ (Rp i).map s) ≫ (Rp i).map u.hom =
      ((adjQ i).unit.app _ ≫ (Rp i).map u.hom) ≫ (Rp i).map (quasiCoherentSingleMap t) := by
    rw [← ht]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
  have h₂ : Epi ((DerivedCategory.homologyFunctor P.Modules 0).map
      (((adjQ i).unit.app _ ≫ (Rp i).map s) ≫ (Rp i).map u.hom).hom) := by
    have hc : IsIso ((Rp i).map u.hom).hom :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _).map ((Rp i).map u.hom)))
    change Epi ((DerivedCategory.homologyFunctor P.Modules 0).map
      (((adjQ i).unit.app _ ≫ (Rp i).map s).hom ≫ ((Rp i).map u.hom).hom))
    rw [Functor.map_comp]
    infer_instance
  rw [h₁] at h₂
  have h₃ : Epi ((DerivedCategory.homologyFunctor P.Modules 0).map
      ((adjQ i).unit.app _ ≫ (Rp i).map u.hom).hom ≫
    (DerivedCategory.homologyFunctor P.Modules 0).map
      ((Rp i).map (quasiCoherentSingleMap t)).hom) := by
    rw [← Functor.map_comp]
    exact h₂
  exact @epi_of_epi _ _ _ _ _ _ _ h₃

/-- An endomorphism $s$ of $\mathcal{O}_V$ is an isomorphism, if
$\mathcal{O}_P \to i_*\mathcal{O}_V$ followed by $i_*s$ is an epimorphism on cohomology in degree
zero. -/
theorem isIso_of_epi_homology_unit_comp [CompactSpace P]
    (s : (Lp i).obj (𝟙_ (quasiCoherentDerivedCategory P)) ⟶ (Lp i).obj (𝟙_ _))
    (hs : Epi ((DerivedCategory.homologyFunctor P.Modules 0).map
      ((adjQ i).unit.app (𝟙_ _) ≫ (Rp i).map s).hom)) : IsIso s := by
  have hV : SheafOfModules.IsInvertible V.sheaf.obj V.ringCatSheaf.property (𝟙_ V.Modules) :=
    isInvertible_tensorUnit V
  have : (𝟙_ V.Modules).IsQuasicoherent := isQuasicoherent_of_isInvertible _
  let kV : singleQuasiCoherentDegreeZero (𝟙_ V.Modules) ≅ 𝟙_ (quasiCoherentDerivedCategory V) :=
    eqToIso (tensorUnit_quasiCoherentDerivedCategory V).symm
  let u : (Lp i).obj (𝟙_ _) ≅ singleQuasiCoherentDegreeZero (𝟙_ V.Modules) :=
    (Functor.Monoidal.εIso (Lp i)).symm ≪≫ kV.symm
  let t : 𝟙_ V.Modules ⟶ 𝟙_ V.Modules :=
    (DerivedCategory.singleFunctor V.Modules 0).preimage (u.inv ≫ s ≫ u.hom).hom
  have ht : u.inv ≫ s ≫ u.hom = quasiCoherentSingleMap t := by
    ext
    exact ((DerivedCategory.singleFunctor V.Modules 0).map_preimage _).symm
  have : Epi t := epi_of_epi_homology_unit_comp i u ht hs
  have : IsIso t := DCAG.Chow.GenuineChern.isIso_of_epi_of_isInvertible t hV hV
  have : IsIso (quasiCoherentSingleMap t) :=
    inferInstanceAs (IsIso (quasiCoherentSingleIso (asIso t)).hom)
  rw [← ht] at this
  have h₄ : s = u.hom ≫ (u.inv ≫ s ≫ u.hom) ≫ u.inv := by simp
  rw [h₄]
  infer_instance

/-- Composition with isomorphisms preserves surjectivity on `H⁰`. -/
private theorem epi_homologyMap_iso_comp {X X' Y Y' : quasiCoherentDerivedCategory P} (β : X ≅ X')
    (g : X' ⟶ Y') (γ : Y' ≅ Y) [Epi ((DerivedCategory.homologyFunctor P.Modules 0).map g.hom)] :
    Epi ((DerivedCategory.homologyFunctor P.Modules 0).map (β.hom ≫ g ≫ γ.hom).hom) := by
  have hb : IsIso β.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map β.hom))
  have hc : IsIso γ.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map γ.hom))
  change Epi ((DerivedCategory.homologyFunctor P.Modules 0).map (β.hom.hom ≫ g.hom ≫ γ.hom.hom))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Let $i \colon V \to P$ be a closed immersion and $0 \to I \to \mathcal{O}_P \to F \to 0$ exact
with $F \cong i_*\mathcal{O}_V$.  Then $I$ is the first term of a distinguished triangle, whose
second morphism is the unit $\mathcal{O}_P \to i_*\mathbf{L}i^*\mathcal{O}_P$. -/
theorem exists_distinguished_unit_of_shortExact [CompactSpace P] {I B F : P.Modules}
    [I.IsQuasicoherent] [B.IsQuasicoherent] [F.IsQuasicoherent] (eB : B ≅ 𝟙_ _)
    (eF : F ≅ (Scheme.Modules.pushforward i).obj (𝟙_ V.Modules)) {f : I ⟶ B} {g : B ⟶ F}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ (a : singleQuasiCoherentDegreeZero I ⟶ 𝟙_ (quasiCoherentDerivedCategory P))
      (b : (Rp i).obj ((Lp i).obj (𝟙_ _)) ⟶ (singleQuasiCoherentDegreeZero I)⟦(1 : ℤ)⟧),
      Triangle.mk a ((adjQ i).unit.app (𝟙_ _)) b ∈ distTriang (quasiCoherentDerivedCategory P) := by
  have := isInvertible_tensorUnit V
  have : (𝟙_ V.Modules).IsQuasicoherent := isQuasicoherent_of_isInvertible _
  have : (𝟙_ P.Modules).IsQuasicoherent :=
    have := isInvertible_tensorUnit P
    isQuasicoherent_of_isInvertible _
  have : ((Scheme.Modules.pushforward i).obj (𝟙_ V.Modules)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom i _
  obtain ⟨f', g', d, hT⟩ := exists_distinguished_quasiCoherentSingle h
  obtain ⟨c⟩ := nonempty_iso_pushforward_quasiCoherentSingle i (𝟙_ V.Modules)
  let kP : singleQuasiCoherentDegreeZero (𝟙_ P.Modules) ≅ 𝟙_ (quasiCoherentDerivedCategory P) :=
    eqToIso (tensorUnit_quasiCoherentDerivedCategory P).symm
  let kV : singleQuasiCoherentDegreeZero (𝟙_ V.Modules) ≅ 𝟙_ (quasiCoherentDerivedCategory V) :=
    eqToIso (tensorUnit_quasiCoherentDerivedCategory V).symm
  let u : (Lp i).obj (𝟙_ _) ≅ singleQuasiCoherentDegreeZero (𝟙_ V.Modules) :=
    (Functor.Monoidal.εIso (Lp i)).symm ≪≫ kV.symm
  let β : singleQuasiCoherentDegreeZero B ≅ 𝟙_ _ := quasiCoherentSingleIso eB ≪≫ kP
  let γ : singleQuasiCoherentDegreeZero F ≅ (Rp i).obj ((Lp i).obj (𝟙_ _)) :=
    quasiCoherentSingleIso eF ≪≫ c.symm ≪≫ (Rp i).mapIso u.symm
  let G := β.inv ≫ g' ≫ γ.hom
  let s := ((adjQ i).homEquiv _ _).symm G
  have hs : (adjQ i).unit.app _ ≫ (Rp i).map s = β.inv ≫ g' ≫ γ.hom :=
    ((adjQ i).homEquiv_unit _ _ s).symm.trans (Equiv.apply_symm_apply _ _)
  have : IsIso s := by
    refine isIso_of_epi_homology_unit_comp i s ?_
    rw [hs]
    have := epi_homology_of_distinguished hT
    exact epi_homologyMap_iso_comp β.symm g' γ
  refine ⟨f' ≫ β.hom, (Rp i).map s ≫ γ.inv ≫ d, isomorphic_distinguished _ hT _ ?_⟩
  exact Triangle.isoMk _ _ (Iso.refl _) β.symm (asIso ((Rp i).map s) ≪≫ γ.symm)
    (by simp) (by simp [reassoc_of% hs]) (by simp)

end DCAG.Duality
