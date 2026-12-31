/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SchemeStageSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, documentation and imports revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStage.ExistsAffineStage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendOpens
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Scheme
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SiteConventionCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineOpenSubspaceOfRepr
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.ClosedImmersionDescent

/-!
# A limit that is a scheme has a stage that is a scheme, under the site convention

Let `X` be the limit of a directed system of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms that satisfies `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.
If `X` is a scheme, then so is some stage.

## Main results

* `Space.DescentSituation.exists_isRepresentable_system_obj_of_siteContainsBaseChangeLimits`: the
  statement above, for a descent situation `AlgebraicGeometry.Space.DescentSituation`, which is such
  a system with a limit and a stage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `D` be a directed inverse system of quasi-separated algebraic spaces over `S` with affine
transition morphisms and limit cone `c`, which satisfies the site convention, and let `V` be a
quasi-compact open subspace of the stage `i₀`. If the inverse image of `V` in the limit is affine,
then the inverse image of `V` in some later stage is affine. -/
theorem
    exists_isAffineSpace_preimage_of_isAffineSpace_preimage_limit_of_siteContainsBaseChangeLimits
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (c : Cone D) (hc : IsLimit c)
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hD : ∀ a : Iᵒᵖ, IsAlgebraicSpace B S hS (D.obj a))
    (hAffine : ∀ {a b : Iᵒᵖ} (f : a ⟶ b), IsAffineHom B S hS (D.map f))
    (hQs : ∀ a : Iᵒᵖ, IsAbsolutelyQuasiSeparated B S hS (D.obj a))
    (i₀ : I) (V : Subfunctor (D.obj (op i₀)))
    (hV : IsOpenSubspace B S hS V) (hVqc : IsQuasiCompactSpace B S hS V.toFunctor)
    (hW : IsAffineSpace B S hS (V.preimage (c.π.app (op i₀))).toFunctor) :
    ∃ (j : I) (hj : i₀ ≤ j),
      IsAffineSpace B S hS (V.preimage (D.map (homOfLE hj).op)).toFunctor := by
  have _ : Nonempty I := ⟨i₀⟩
  let G := limitTailForget i₀
  let τ := limitTailToStage D (le_refl i₀)
  have hσ j : (c.whisker G).π.app j ≫ τ.app j = c.π.app (op i₀) := c.w (homOfLE j.unop.2).op
  have hpre j : IsOpenSubspace B S hS (V.preimage (τ.app j)) :=
    isOpenSubspace_preimage B S hS (τ.app j) V (hD (op i₀)) (hD (G.obj j)) hV
  have hfrom j : IsAffineHom B S hS (V.fromPreimage (τ.app j)) :=
    isAffineHom_of_isPullback (Subfunctor.isPullback_fromPreimage V (τ.app j)).flip
      (hAffine (homOfLE j.unop.2).op)
  have hVqs : IsAbsolutelyQuasiSeparated B S hS V.toFunctor :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hV.1 (hQs (op i₀))
      (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS hV.2)))
  let E : DescentSituation B S hS (LimitTail I i₀) :=
    { system := Subfunctor.preimageDiagram τ V
      algebraicSpace j := (hpre (op j)).1
      transition_affine φ := isAffineHom_of_isPullback
        (Subfunctor.isPullback_preimageDiagram_map τ V φ).flip (hAffine (G.map φ))
      quasiCompact j := isQuasiCompactSpace_source_of_isQuasiCompact B S hS hV.1 hVqc
        (isQuasiCompact_of_isAffineHom B S hS _ (hpre (op j)).1 hV.1 (hfrom (op j)))
      quasiSeparated j := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS (hpre (op j)).1
        hVqs (isQuasiSeparated_of_isAffineHom B S hS _ (hpre (op j)).1 hV.1 (hfrom (op j)))
      limitCone := Subfunctor.preimageCone τ V hσ
      isLimit := Subfunctor.isLimitPreimageCone τ V hσ
        ((Functor.Initial.isLimitWhiskerEquiv G c).symm hc)
      limitAlgebraicSpace := hW.isAlgebraicSpace
      base := ⟨i₀, le_rfl⟩ }
  obtain ⟨j, -, hj⟩ := E.exists_isAffineSpace_system_obj_of_siteContainsBaseChangeLimits
    (SiteContainsBaseChangeLimits.preimageDiagram G τ V hAffine hconv) hW
  exact ⟨j.1, j.2, hj⟩

namespace DescentSituation

variable {B S hS}

/-- Let the system of a descent situation satisfy the site convention
`SiteContainsBaseChangeLimits`, and let its limit be a scheme. Every point of the limit maps into
the schematic locus of some stage. -/
theorem exists_pointsMap_mem_range_schematicLocus {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    [(limit D.system).IsRepresentable] (x : points B S hS (limit D.system)) :
    ∃ a : Iᵒᵖ, pointsMap B S hS (limit D.system) (limit.π D.system a) x ∈
      Set.range (pointsMap B S hS (schematicLocus B S hS (D.system.obj a)).toFunctor
        (schematicLocus B S hS (D.system.obj a)).ι) := by
  have hD (a : Iᵒᵖ) : IsAlgebraicSpace B S hS (D.system.obj a) := D.algebraicSpace a.unop
  have _ : Nonempty I := ⟨D.base⟩
  obtain ⟨U, hU⟩ := exists_affineOpen_mem_openSubspaceOfRepr B S hS x
  let W := openSubspaceOfRepr B S hS (limit D.system) U.1
  have hWaff : IsAffineSpace B S hS W.toFunctor := isAffineSpace_openSubspaceOfRepr B S hS U
  obtain ⟨b, V, hV, hVqc, hVpre⟩ :=
    exists_isOpenSubspace_isQuasiCompactSpace_preimage_eq_of_siteContainsBaseChangeLimits
      B S hS D.system hconv (D.limitAlgebraicSpace.of_iso
        (D.isLimit.conePointUniqueUpToIso (limit.isLimit D.system))) hD D.transition_affine W
      (isOpenSubspace_openSubspaceOfRepr B S hS U.1) hWaff.isQuasiCompactSpace
  obtain ⟨j, hj, T, -, ⟨eT⟩⟩ :=
    exists_isAffineSpace_preimage_of_isAffineSpace_preimage_limit_of_siteContainsBaseChangeLimits
      B S hS D.system (limit.cone D.system) (limit.isLimit D.system) hconv hD
      D.transition_affine (fun a ↦ D.quasiSeparated a.unop) b.unop V hV hVqc
      (by rw [limit.cone_π, hVpre]; exact hWaff)
  let P := V.preimage (D.system.map (homOfLE hj).op)
  refine ⟨op j, range_pointsMap_ι_le_schematicLocus B S hS P
    (isOpenSubspace_preimage B S hS _ V (hD _) (hD _) hV)
    (isRepresentable_of_natIso (yoneda.obj T) eT.symm) ?_⟩
  have hP : P.preimage (limit.π D.system (op j)) = W := by
    rw [← Subfunctor.preimage_comp, limit.w D.system (homOfLE hj).op, hVpre]
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pointsMap B S hS _ (P.preimage (limit.π D.system (op j))).ι) :=
    hP ▸ hU
  exact ⟨pointsMap B S hS _ (P.fromPreimage (limit.π D.system (op j))) y, by
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.fromPreimage_ι]⟩

/-- If the limit `X` of a descent situation that satisfies the site convention
`SiteContainsBaseChangeLimits` is a scheme, then some stage `X_i` is a scheme. -/
@[stacks 07SR]
theorem exists_isRepresentable_system_obj_of_siteContainsBaseChangeLimits {I : Type u}
    [Preorder I] [IsDirected I (· ≤ ·)]
    (D : DescentSituation B S hS I) (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (hX : D.limitCone.pt.IsRepresentable) :
    ∃ i, (D.system.obj (op i)).IsRepresentable := by
  let e := D.isLimit.conePointUniqueUpToIso (limit.isLimit D.system)
  have _ : Nonempty I := ⟨D.base⟩
  have _ : D.limitCone.pt.IsRepresentable := hX
  have _ : (limit D.system).IsRepresentable := isRepresentable_of_natIso _ e
  obtain ⟨a, ha⟩ :=
    exists_isRepresentable_obj_of_forall_mem_schematicLocus_of_siteContainsBaseChangeLimits
      B S hS D.system hconv (D.limitAlgebraicSpace.of_iso e) (fun a ↦ D.algebraicSpace a.unop)
      D.transition_affine (fun a ↦ D.quasiCompact a.unop)
      (D.exists_pointsMap_mem_range_schematicLocus hconv)
  exact ⟨a.unop, ha⟩

end DescentSituation

end AlgebraicGeometry.Space

end
