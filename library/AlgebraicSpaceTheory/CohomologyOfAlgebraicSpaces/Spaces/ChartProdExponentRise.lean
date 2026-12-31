/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartProdExponentRise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartComponentDetermination
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartIdealPowHomEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartProdHomRestrictAgreement

/-!
# Agreement on `A ⨯ A` after raising the exponent

Let `ℐ` be a sheaf of ideals on an algebraic space `X`, `U = X ∖ V(ℐ)`, and `𝒢`, `ℱ` modules on `X`.
Let `φ : Iᵏ · 𝒢|_A ⟶ ℱ|_A` on the scheme of an étale chart `A` extend the morphism given by `θ :
𝒢|_U ⟶ ℱ|_U`.  The two pullbacks to `A ⨯ A` of the morphism `(ℐᵏ𝒢)|_A ⟶ ℱ|_A` given by `φ` agree
over `U`, hence after restriction to `ℐⁿ𝒢` for some `n ≥ k`.

## Main results

* `exists_homRestr_prod_eq`: the agreement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 03EM, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Restriction to a slice -/

/-- The restriction of a morphism to a smaller slice is a morphism of sheaves of modules. -/
theorem exists_val_eq_homRestr (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    {A A' : SmallEtale B S hS X.1} (p : A' ⟶ A) (α : M.over A ⟶ N.over A) :
    ∃ β : M.over A' ⟶ N.over A',
      β.val = homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) M.val N.val p α.val :=
  ⟨⟨homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) M.val N.val p α.val⟩, rfl⟩

/-- The restriction to a slice of a morphism of `𝒪_X`-modules, followed by a morphism on the slice.
-/
theorem overFunctor_map_comp_val (M M' N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (u : M ⟶ M') (Y : SmallEtale B S hS X.1) (γ : M'.over Y ⟶ N.over Y) :
    ((SheafOfModules.overFunctor (structureRingSheaf B S hS X) Y).map u ≫ γ).val =
      (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) Y).map u.val ≫ γ.val := rfl

/-! ### The morphism `chartAlpha` for a larger exponent -/

variable (I : IdealSheaves B S hS X.1 X.2)
    (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G F : Modules.{u, u} B S hS X.1 X.2) (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1)

/-- The chart transport at a raised exponent is the chart transport at the original exponent
precomposed with the restriction to the slice of the inclusion `ℐⁿ𝒢 ⟶ ℐᵏ𝒢`, read on underlying
morphisms of presheaves of modules.  This is `chartAlpha_idealPowSmulMap_comp`. -/
theorem chartAlphaSheaf_idealPowSmulMap_comp_val (k n : ℕ) (h : k ≤ n)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A n
          (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
            (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h ≫ φ)).val =
      (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) A).map
          (idealPowModuleHomOfLE I G h).val ≫
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val :=
  (congrArg
        (fun m : (asStructureSheafModule B S hS X (idealPowModule I n G)).over A ⟶
            (asStructureSheafModule B S hS X F).over A => m.val)
        (chartAlpha_idealPowSmulMap_comp B S hS X I hIc G F hNo hIq hFq hG A h φ)).trans
    (overFunctor_map_comp_val B S hS X
      (asStructureSheafModule B S hS X (idealPowModule I n G))
      (asStructureSheafModule B S hS X (idealPowModule I k G))
      (asStructureSheafModule B S hS X F) (idealPowModuleHomOfLE I G h) A
      (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ))

/-- Relocalizing the chart transport at a raised exponent to the kernel pair is precomposing the
relocalization at the original exponent with the restriction of the inclusion `ℐⁿ𝒢 ⟶ ℐᵏ𝒢`. -/
theorem homRestr_chartAlphaSheaf_idealPowSmulMap_comp_val (k n : ℕ) (h : k ≤ n)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (p : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
    (β : (asStructureSheafModule B S hS X (idealPowModule I k G)).over
        (A ⨯ A : SmallEtale B S hS X.1) ⟶
      (asStructureSheafModule B S hS X F).over (A ⨯ A : SmallEtale B S hS X.1))
    (hβ : β.val =
      homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val p
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val) :
    homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I n G).val F.val p
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A n
          (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
            (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) h ≫ φ)).val =
      ((SheafOfModules.overFunctor (structureRingSheaf B S hS X)
          (A ⨯ A : SmallEtale B S hS X.1)).map (idealPowModuleHomOfLE I G h) ≫ β).val :=
  (congrArg
        (fun z : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) A).obj
              (idealPowModule I n G).val ⟶
            (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2) A).obj F.val =>
          homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I n G).val F.val
            p z)
        (chartAlphaSheaf_idealPowSmulMap_comp_val B S hS X I hIc G F hNo hIq hFq hG A k n h
          φ)).trans
    ((DCAG.PresheafOfModules.homRestr_restrFun_map_comp
          (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I n G).val
          (idealPowModule I k G).val F.val (idealPowModuleHomOfLE I G h).val p
          (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val).trans
      ((congrArg
          (fun z : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
                (A ⨯ A : SmallEtale B S hS X.1)).obj (idealPowModule I k G).val ⟶
              (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
                (A ⨯ A : SmallEtale B S hS X.1)).obj F.val =>
            (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
                (A ⨯ A : SmallEtale B S hS X.1)).map (idealPowModuleHomOfLE I G h).val ≫ z)
          hβ).symm.trans
        (overFunctor_map_comp_val B S hS X
          (asStructureSheafModule B S hS X (idealPowModule I n G))
          (asStructureSheafModule B S hS X (idealPowModule I k G))
          (asStructureSheafModule B S hS X F) (idealPowModuleHomOfLE I G h)
          (A ⨯ A : SmallEtale B S hS X.1) β).symm))

/-! ### The exponent rise -/

variable (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
    (restrictToIdealComplement B S hS X I).obj F)

include hFq hG in
/-- Let the scheme of the chart `A` be Noetherian.  Two morphisms `Iᵏ 𝒢|_A ⟶ ℱ|_A` that agree over
the complement of the zero locus of `I` agree on `Iⁿ 𝒢|_A` for some `n ≥ k`. -/
private theorem exists_idealPowSmulMap_comp_eq
    (hN : _root_.AlgebraicGeometry.IsNoetherian (chartScheme A)) (k : ℕ)
    (ψ₁ ψ₂ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (h : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) ψ₁ =
      DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) ψ₂) :
    ∃ (n : ℕ) (hkn : k ≤ n),
      DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
          (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) hkn ≫ ψ₁ =
        DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
          (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) hkn ≫ ψ₂ := by
  have _ := isCoherent_chartPush B S hS X G hG A hN.toIsLocallyNoetherian
  have _ := isQuasicoherent_chartPush B S hS X F hFq A
  have _ : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hι := DCAG.AlgebraicGeometry.IdealPowerColimit.canonicalMapToHomRestrict_injective
    (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) (chartPush B S hS X F A)
    ((DCAG.AlgebraicGeometry.IdealPowerColimit.canonicalMapToHomRestrict_ι _ _ _ k ψ₁).trans
      (h.trans
        (DCAG.AlgebraicGeometry.IdealPowerColimit.canonicalMapToHomRestrict_ι _ _ _ k ψ₂).symm))
  obtain ⟨n, f, g, hfg⟩ := Limits.Concrete.colimit_exists_of_rep_eq
    (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulHomSystem
      (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A)
      (chartPush B S hS X F A)) ψ₁ ψ₂ hι
  obtain rfl : f = g := Subsingleton.elim f g
  exact ⟨n, leOfHom f, hfg⟩

/-- The restriction along `p : A ⨯ A ⟶ A` of the transport of a morphism on the scheme of `A` is the
transport of a morphism on the scheme of `A ⨯ A`. -/
private theorem exists_chartAlphaSheaf_val_eq_homRestr (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (p : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A) :
    ∃ ψ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
          (idealSheafDataOfChart B S hS X I hIc (A ⨯ A)) k (chartPush B S hS X G (A ⨯ A)) ⟶
        chartPush B S hS X F (A ⨯ A),
      (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ).val =
        homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val p
          (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val := by
  obtain ⟨β, hβ⟩ := exists_val_eq_homRestr B S hS X
    (asStructureSheafModule B S hS X (idealPowModule I k G)) (asStructureSheafModule B S hS X F)
    p (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ)
  obtain ⟨ψ, hψ⟩ := (bijective_chartAlpha B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k).2 β
  exact ⟨ψ, by rw [← hβ, ← hψ]⟩

/-- The exponent rise.  On a chart whose kernel pair has Noetherian scheme, a morphism on the
chart's scheme restricting to the transport of `θ` can be replaced by one at a possibly larger
exponent, still restricting to the transport of `θ`, whose chart transport has equal relocalizations
along the two projections of the kernel pair. -/
theorem exists_homRestr_prod_eq
    (hNoP : _root_.AlgebraicGeometry.IsNoetherian
      (chartScheme (A ⨯ A : SmallEtale B S hS X.1)))
    (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A) :
    ∃ (n : ℕ) (φ' : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) n (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A),
      DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
            (idealSheafDataOfChart B S hS X I hIc A)
            (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
              (idealSheafDataOfChart B S hS X I hIc A)) φ' =
          chartThetaOver B S hS X I hIc G F θ A ∧
        homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I n G).val F.val
            (Limits.prod.fst : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
            (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A n φ').val =
          homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I n G).val F.val
            (Limits.prod.snd : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
            (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A n φ').val := by
  obtain ⟨ψ₁, h₁⟩ := exists_chartAlphaSheaf_val_eq_homRestr B S hS X I hIc G F hNo hIq hFq hG A
    k φ Limits.prod.fst
  obtain ⟨ψ₂, h₂⟩ := exists_chartAlphaSheaf_val_eq_homRestr B S hS X I hIc G F hNo hIq hFq hG A
    k φ Limits.prod.snd
  obtain ⟨n, hkn, hn⟩ := exists_idealPowSmulMap_comp_eq B S hS X I hIc G F hFq hG (A ⨯ A) hNoP k ψ₁
    ψ₂ (homRestrict_eq_of_chartAlphaSheaf_val_eq_homRestr_prod B S hS X I hIc G F θ hNo hIq hFq
      hG A k φ hφ ψ₁ ψ₂ h₁ h₂)
  refine ⟨n, DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmulMap
    (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A) hkn ≫ φ,
    (DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict_idealPowSmulMap
      (idealSheafDataOfChart B S hS X I hIc A)
      (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
        (idealSheafDataOfChart B S hS X I hIc A)) hkn φ).trans hφ, ?_⟩
  refine (homRestr_chartAlphaSheaf_idealPowSmulMap_comp_val B S hS X I hIc G F hNo hIq hFq hG A
    k n hkn φ Limits.prod.fst _ h₁).trans (Eq.trans ?_
      (homRestr_chartAlphaSheaf_idealPowSmulMap_comp_val B S hS X I hIc G F hNo hIq hFq hG A
        k n hkn φ Limits.prod.snd _ h₂).symm)
  exact congrArg SheafOfModules.Hom.val ((chartAlpha_idealPowSmulMap_comp B S hS X I hIc G F
    hNo hIq hFq hG (A ⨯ A) hkn ψ₁).symm.trans ((congrArg (chartAlpha B S hS X I hIc G F hNo hIq
      hFq hG (A ⨯ A) n) hn).trans (chartAlpha_idealPowSmulMap_comp B S hS X I hIc G F hNo hIq
        hFq hG (A ⨯ A) hkn ψ₂)))

end AlgebraicGeometry.Space

end
