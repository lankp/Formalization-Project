/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/AffineExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraAffineTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.AffineExtensionCore
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.GeometryAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesProperties
public import Preliminaries.Categories.Abelian.GraphKernelAdjunction

/-!
# Extension of modules of finite presentation from an open subspace of an affine space

Let `j : P ⟶ V` be an open immersion of a quasi-compact algebraic space into an affine one, `F` a
quasi-coherent `𝒪_V`-module and `G ⟶ F|_P` a map from an `𝒪_P`-module of finite presentation. The
module `G` and the map extend to `V`, also with a given global section.

## References

* [Stacks Project, Tag 01PI](https://stacks.math.columbia.edu/tag/01PI)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `F` be a quasi-coherent `𝒪_V`-module and `ψ : G ⟶ F|_P` a map from an `𝒪_P`-module of finite
presentation. The kernel of `F ⊕ j_*G ⟶ j_*(F|_P)` is quasi-coherent. -/
theorem isQuasicoherentOnSite_graphKernel_of_isAffineSpace
    {V P : AlgebraicSpaces B S hS} (hV : IsAffineSpace B S hS V.1) (j : P ⟶ V)
    (hj : IsOpenImmersion B S hS j.hom) (hP : IsQuasiCompactSpace B S hS P.1)
    (F : Modules.{u, u} B S hS V.1 V.2) (hF : F.IsQuasicoherentOnSite)
    (GP : Modules.{u, u} B S hS P.1 P.2) (hGP : GP.IsFinitePresentation)
    (ψ : GP ⟶ (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj F) :
    (DCAG.GraphKernel.graphKernel
      (etaleModulePullbackAdjunction B S hS j (isEtale_of_isOpenImmersion B S hS hj)) F ψ
      ).IsQuasicoherentOnSite := by
  have hje : IsEtale B S hS j.hom := isEtale_of_isOpenImmersion B S hS hj
  have hjqc : IsQuasiCompact B S hS j.hom :=
    AffineExtension.isQuasiCompact_of_isAffineSpace B S hS P.2 hP hV j.hom
  have hjqs : IsQuasiSeparated B S hS j.hom :=
    isQuasiSeparated_of_mono B S hS j.hom (mono_of_presheaf_isOpenImmersion hj)
  exact (isQuasicoherentOnSite_kernel_and_cokernel B S hS V.1 V.2
    (DCAG.GraphKernel.graphKernelMap
      (etaleModulePullbackAdjunction B S hS j hje) F ψ)
    (SheafOfModules.IsQuasicoherentOnSite.biprod
      (fun M _ _ a h ↦ DCAG.SheafOfModules.hasGlobalPresentation_overMap M a h) hF
      (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS j hjqc hjqs GP
        (DCAG.SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentation GP)))
    (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS j hjqc hjqs _
      (isQuasicoherentOnSite_etaleModulePullback B S hS j hje F hF))).1

/-- The restriction of `𝒪_V` to `P` is `𝒪_P`, compatibly with the restriction of global sections. -/
theorem exists_isIso_unit_comparison {V P : AlgebraicSpaces B S hS} (j : P ⟶ V)
    (hj : IsOpenImmersion B S hS j.hom) (hP : IsQuasiCompactSpace B S hS P.1) :
    ∃ κ : SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS P.1 P.2).O) ⟶
        (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj
          (SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS V.1 V.2).O)),
      IsIso κ ∧ ∀ (M : Modules.{u, u} B S hS V.1 V.2) (s : M.val.sections),
        ((etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj
          M).unitHomEquiv (κ ≫ (etaleModulePullback.{u, u} B S hS j
            (isEtale_of_isOpenImmersion B S hS hj)).map (M.unitHomEquiv.symm s)) =
          restrictSections B S hS j (isEtale_of_isOpenImmersion B S hS hj) s := by
  have hje : IsEtale B S hS j.hom := isEtale_of_isOpenImmersion B S hS hj
  let L := etaleModulePullback.{u, u} B S hS j hje
  obtain ⟨U, a, -, hasurj, haet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS P.1 P.2).mp hP
  have hWcov := SmallEtale.coversTop_of_isSurjective B S hS P.1 P.2
    ⟨CostructuredArrow.mk a, presheaf_etale_of_isEtale B S hS haet⟩
    (isSurjective_of_presheafSurjective B S hS a hasurj)
  let OV := SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS V.1 V.2).O)
  let κ := (L.obj OV).unitHomEquiv.symm (restrictSections B S hS j hje (OV.unitHomEquiv (𝟙 OV)))
  refine ⟨κ, ?_, fun M s ↦ ?_⟩
  · refine AffineExtension.isIso_of_bijective_app_of_coversTop B S hS P.2 hWcov κ
      fun A _ _ ↦ ?_
    have hid : ∀ b, κ.val.app (op A) b = b := fun b ↦
      (AffineExtension.unitHomEquiv_symm_val_app _ _ (op A) b).trans
        (mul_one (M := chartRing B S hS P.1 P.2 A) b)
    exact ⟨fun b b' hbb ↦ by rwa [hid, hid] at hbb, fun b ↦ ⟨b, hid b⟩⟩
  · rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
    change restrictSections B S hS j hje (M.unitHomEquiv (𝟙 OV ≫ M.unitHomEquiv.symm s)) = _
    rw [Category.id_comp, Equiv.apply_symm_apply]

/-- Let `ψ : G ⟶ F|_P` be a map of `𝒪_P`-modules. A global section of `F` whose restriction to `P`
is the image of a global section of `G` lifts to a global section of the kernel of `F ⊕ j_*G ⟶
j_*(F|_P)`. -/
theorem exists_graphKernel_sections_lift {V P : AlgebraicSpaces B S hS} (j : P ⟶ V)
    (hj : IsOpenImmersion B S hS j.hom) (hP : IsQuasiCompactSpace B S hS P.1)
    (F : Modules.{u, u} B S hS V.1 V.2) (GP : Modules.{u, u} B S hS P.1 P.2)
    (ψ : GP ⟶ (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj F)
    (m : F.val.sections) (g : GP.val.sections)
    (hg : PresheafOfModules.sectionsMap ψ.val g =
      restrictSections B S hS j (isEtale_of_isOpenImmersion B S hS hj) m) :
    ∃ q : (DCAG.GraphKernel.graphKernel
        (etaleModulePullbackAdjunction B S hS j (isEtale_of_isOpenImmersion B S hS hj)) F ψ
        ).val.sections,
      PresheafOfModules.sectionsMap (DCAG.GraphKernel.graphKernelProjection
        (etaleModulePullbackAdjunction B S hS j (isEtale_of_isOpenImmersion B S hS hj)) F ψ).val
        q = m := by
  let L := etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)
  let R := modulePushforward B S hS j
  let adj := etaleModulePullbackAdjunction B S hS j (isEtale_of_isOpenImmersion B S hS hj)
  let Q := DCAG.GraphKernel.graphKernel adj F ψ
  let p : Q ⟶ F := DCAG.GraphKernel.graphKernelProjection adj F ψ
  obtain ⟨κ, hκiso, hκs⟩ := exists_isIso_unit_comparison B S hS j hj hP
  let mh := F.unitHomEquiv.symm m
  let gh := GP.unitHomEquiv.symm g
  have hκm : κ ≫ L.map mh = gh ≫ ψ := (L.obj F).unitHomEquiv.injective <| by
    rw [hκs F m, SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
    exact hg.symm
  let x := adj.homEquiv _ _ (inv κ ≫ gh)
  have hx : mh ≫ adj.unit.app F = x ≫ R.map ψ := by
    have h1 : x ≫ R.map ψ = adj.homEquiv _ _ ((inv κ ≫ gh) ≫ ψ) :=
      (adj.homEquiv_naturality_right _ _).symm
    rw [h1, Category.assoc, ← hκm, IsIso.inv_hom_id_assoc, adj.homEquiv_unit,
      adj.unit_naturality]
  let qh : _ ⟶ Q := kernel.lift (DCAG.GraphKernel.graphKernelMap adj F ψ)
    (biprod.lift mh x) (by
      rw [DCAG.GraphKernel.graphKernelMap, biprod.lift_desc, Preadditive.comp_neg, hx,
        add_neg_cancel])
  have hqp : qh ≫ p = mh := by
    change kernel.lift _ _ _ ≫ kernel.ι _ ≫ biprod.fst = mh
    rw [kernel.lift_ι_assoc, biprod.lift_fst]
  refine ⟨Q.unitHomEquiv qh, ?_⟩
  change F.unitHomEquiv (qh ≫ p) = m
  rw [hqp, Equiv.apply_symm_apply]

/-- Let `Q` be a quasi-coherent `𝒪_V`-module whose restriction to `P` is of finite presentation,
and `q` a global section of `Q`. There is a map `H ⟶ Q` from an `𝒪_V`-module of finite presentation
that is an isomorphism over `P` and has `q` in its image. -/
private theorem exists_isFinitePresentation_isIso_map
    {V P : AlgebraicSpaces B S hS} (hV : IsAffineSpace B S hS V.1) (j : P ⟶ V)
    (hj : IsOpenImmersion B S hS j.hom) (hP : IsQuasiCompactSpace B S hS P.1)
    (Q : Modules.{u, u} B S hS V.1 V.2) (hQ : Q.IsQuasicoherentOnSite)
    (hQP : ((etaleModulePullback.{u, u} B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).obj Q).IsFinitePresentation)
    (q : Q.val.sections) :
    ∃ (H : Modules.{u, u} B S hS V.1 V.2) (_ : H.IsFinitePresentation) (ψ : H ⟶ Q)
      (h : H.val.sections), PresheafOfModules.sectionsMap ψ.val h = q ∧
        IsIso ((etaleModulePullback.{u, u} B S hS j
          (isEtale_of_isOpenImmersion B S hS hj)).map ψ) := by
  have hje : IsEtale B S hS j.hom := isEtale_of_isOpenImmersion B S hS hj
  let L := etaleModulePullback.{u, u} B S hS j hje
  obtain ⟨U, a, hUaff, hasurj, haet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS P.1 P.2).mp hP
  let W : SmallEtale B S hS P.1 := ⟨CostructuredArrow.mk a, presheaf_etale_of_isEtale B S hS haet⟩
  let Φ := smallEtalePostcomp B S hS j hje
  have hW'a : IsAffine ((SmallEtale.toOver B S hS V.1 ⋙ BigFppfOver.toScheme B S hS).obj
    (Φ.obj W)) := hUaff
  have hfpW : Module.FinitePresentation (chartRing B S hS V.1 V.2 (Φ.obj W))
      (Q.val.obj (op (Φ.obj W))) :=
    module_finitePresentation_sections_of_isFinitePresentationOnSite (L.obj Q)
      (DCAG.SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentation (L.obj Q))
      (AffineExtension.isFinitePresentationOnSite_of_isFinitePresentation B S hS P.2 _ hQP)
      W hUaff
  obtain ⟨T, hTaff, ⟨e⟩⟩ := hV
  obtain ⟨H, hH, ψ, h, hh, hbij⟩ :=
    AffineExtension.exists_isFinitePresentation_bijective_of_isTerminal B S hS V.2
      (isoChartIsTerminal B S hS e) hTaff Q hQ hW'a hfpW q
  exact ⟨H, hH, ψ, h, hh, AffineExtension.isIso_of_bijective_app_of_coversTop B S hS P.2
    (SmallEtale.coversTop_of_isSurjective B S hS P.1 P.2 W
      (isSurjective_of_presheafSurjective B S hS a hasurj)) (L.map ψ)
    fun A hA ⟨f⟩ ↦ hbij (Φ.obj A) hA ⟨Φ.map f⟩⟩

/-- Let `V` be affine, `j : P ⟶ V` an open immersion with `P` quasi-compact, `F` a quasi-coherent
`𝒪_V`-module and `ψ : G ⟶ F|_P` a map from an `𝒪_P`-module of finite presentation. Let `m` be a
global section of `F` whose restriction to `P` is the image of a global section of `G`. There is a
map `H ⟶ F` from an `𝒪_V`-module of finite presentation that restricts to `ψ` on `P` and has `m` in
its image. See also [SGA, 6 0 2.5]. -/
theorem exists_isFinitePresentation_extension_of_isAffineSpace
    {V P : AlgebraicSpaces B S hS} (hV : IsAffineSpace B S hS V.1) (j : P ⟶ V)
    (hj : IsOpenImmersion B S hS j.hom) (hP : IsQuasiCompactSpace B S hS P.1)
    (F : Modules.{u, u} B S hS V.1 V.2) (hF : F.IsQuasicoherentOnSite)
    (GP : Modules.{u, u} B S hS P.1 P.2) (hGP : GP.IsFinitePresentation)
    (ψ : GP ⟶ (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj F)
    (m : F.val.sections) (g : GP.val.sections)
    (hg : PresheafOfModules.sectionsMap ψ.val g =
      restrictSections B S hS j (isEtale_of_isOpenImmersion B S hS hj) m) :
    ∃ (H : Modules.{u, u} B S hS V.1 V.2) (_ : H.IsFinitePresentation) (ψV : H ⟶ F)
      (θ : (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj H ≅ GP)
      (h : H.val.sections),
      θ.hom ≫ ψ = (etaleModulePullback.{u, u} B S hS j
          (isEtale_of_isOpenImmersion B S hS hj)).map ψV ∧
        PresheafOfModules.sectionsMap ψV.val h = m := by
  have hje : IsEtale B S hS j.hom := isEtale_of_isOpenImmersion B S hS hj
  let L := etaleModulePullback.{u, u} B S hS j hje
  have hLadd : L.Additive := etaleModulePullback_additive B S hS j hje
  have hLlim : PreservesFiniteLimits L := preservesFiniteLimits_etaleModulePullback B S hS j hje
  have hff := fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj
  have hRfull : (modulePushforward B S hS j).Full := hff.full
  have hRfaith : (modulePushforward B S hS j).Faithful := hff.faithful
  let adj := etaleModulePullbackAdjunction B S hS j hje
  let p := DCAG.GraphKernel.graphKernelProjection adj F ψ
  let e₀ := DCAG.GraphKernel.graphKernelPullbackIso adj F ψ
  have he₀ : e₀.hom ≫ ψ = L.map p := DCAG.GraphKernel.graphKernelPullbackIso_hom_comp adj F ψ
  obtain ⟨q, hq⟩ := exists_graphKernel_sections_lift B S hS j hj hP F GP ψ m g hg
  obtain ⟨H, hH, ψQ, h, hh, hiso⟩ := exists_isFinitePresentation_isIso_map B S hS hV j hj hP _
    (isQuasicoherentOnSite_graphKernel_of_isAffineSpace B S hS hV j hj hP F hF GP hGP ψ)
    ((SheafOfModules.isFinitePresentation _).prop_of_iso e₀.symm hGP) q
  refine ⟨H, hH, ψQ ≫ p, asIso (L.map ψQ) ≪≫ e₀, h, ?_, ?_⟩
  · rw [Iso.trans_hom, asIso_hom, Category.assoc, he₀, ← Functor.map_comp]
  · change PresheafOfModules.sectionsMap p.val (PresheafOfModules.sectionsMap ψQ.val h) = m
    rw [hh, hq]

end AlgebraicGeometry.Space

end
