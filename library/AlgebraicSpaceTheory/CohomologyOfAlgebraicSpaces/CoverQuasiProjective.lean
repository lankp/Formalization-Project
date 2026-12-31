/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverQuasiProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartCompactification
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverProper
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FibrePowerProjective

/-!
# The covering scheme in Chow's lemma is quasi-projective

## Main results

* `AlgebraicGeometry.Space.isHQuasiProjective_chowCoverObj_hom`: if `Y` is H-projective over an
  affine scheme `S` and `W` is quasi-compact, then `X'` is H-quasi-projective over `S`.
* `AlgebraicGeometry.Space.isProper_and_isHQuasiProjective_chowCoverHom`: then `X' ⟶ X` is also
  proper.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The fibre product over `S` of `n + 1` H-projective schemes of the site is H-projective. -/
theorem isProjectiveMorphism_overProdObj_hom {n : ℕ} (Y : Fin (n + 1) → BigFppfOver B S hS)
    (hY : ∀ i, IsProjectiveMorphism (B.inclusion.map (Y i).hom)) :
    IsProjectiveMorphism (B.inclusion.map (overProdObj B S hS Y).hom) := by
  rw [overProdObj_hom]
  exact isProjectiveMorphism_overProd_hom n (fun i ↦ B.inclusion.map (Y i).hom) hY

variable (X : AlgebraicSpaces B S hS) (Wch : BigFppfOver B S hS)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B S hS c) (hsep : IsSeparated B S hS c)
    (Yo : BigFppfOver B S hS) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B S hS X
      (SpacesEtale.diagonalComplement B S hS X
        (SpacesEtale.chartObj B S hS X Wch c hc) (n + 1) hsep)).obj)

/-- If `Y` is H-projective over `S`, then so is `Z`. -/
theorem isProjectiveMorphism_chowImageObj_hom
    (hYo : IsProjectiveMorphism (B.inclusion.map Yo.hom)) :
    IsProjectiveMorphism
      (B.inclusion.map (chowImageObj B S hS X Wch c hc hsep Yo j n V e).hom) := by
  rw [show chowImageObj B S hS X Wch c hc hsep Yo j n V e =
      schemeImageObj B S hS (chowToOverProd B S hS X Wch c hc hsep Yo j n V e) from rfl,
    schemeImageObj_hom]
  exact isProjectiveMorphism_isClosedImmersion_comp
    (((BigFppfOver.toScheme B S hS).map
      (chowToOverProd B S hS X Wch c hc hsep Yo j n V e)).imageι)
    (B.inclusion.map (overProdObj B S hS (fun _ : Fin (n + 1) ↦ Yo)).hom)
    (isProjectiveMorphism_overProdObj_hom B S hS (fun _ : Fin (n + 1) ↦ Yo) fun _ ↦ hYo)

/-- If `Y` is proper over `S`, then the projection `gᵢ : Z ⟶ Y` is quasi-compact. -/
theorem quasiCompact_chowProj
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom)) (i : Fin (n + 1)) :
    AlgebraicGeometry.QuasiCompact (chowProj B S hS X Wch c hc hsep Yo j n V e i) := by
  have := isProper_chowProj B S hS X Wch c hc hsep Yo j n V e i hYo
  infer_instance

variable (hj : _root_.AlgebraicGeometry.IsOpenImmersion
  ((BigFppfOver.toScheme B S hS).map j))

/-- If the chart `W` is quasi-compact, then so is its image in `Y`. -/
theorem isCompact_chartOpensRange
    (hWc : CompactSpace ((BigFppfOver.toScheme B S hS).obj Wch)) :
    IsCompact ((chartOpensRange B S hS j hj : ((BigFppfOver.toScheme B S hS).obj Yo).Opens) :
      Set ((BigFppfOver.toScheme B S hS).obj Yo)) := by
  have := hWc
  rw [show ((chartOpensRange B S hS j hj : ((BigFppfOver.toScheme B S hS).obj Yo).Opens) :
      Set ((BigFppfOver.toScheme B S hS).obj Yo)) =
      Set.range ((BigFppfOver.toScheme B S hS).map j).base from
    Scheme.Hom.coe_opensRange _]
  exact isCompact_range ((BigFppfOver.toScheme B S hS).map j).base.hom.continuous

/-- The union of the preimages of a quasi-compact open subset under finitely many quasi-compact
morphisms is quasi-compact. -/
theorem compactSpace_unionPreimageObj (Z : BigFppfOver B S hS) {Y : Scheme.{u}} {m : ℕ}
    (g : Fin m → (Z.left.obj ⟶ Y)) (W : Y.Opens)
    (hg : ∀ i, AlgebraicGeometry.QuasiCompact (g i)) (hW : IsCompact (W : Set Y)) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj (unionPreimageObj B S hS Z g W)) := by
  have h : IsCompact ((unionPreimageOpens B S hS Z g W : Z.left.obj.Opens) :
      Set Z.left.obj) := by
    rw [show ((unionPreimageOpens B S hS Z g W : Z.left.obj.Opens) : Set Z.left.obj) =
        ⋃ i, ((g i ⁻¹ᵁ W : Z.left.obj.Opens) : Set Z.left.obj) from by
      simp [unionPreimageOpens]]
    refine isCompact_iUnion fun i ↦ ?_
    have := hg i
    exact AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := g i) (W : Set Y) W.2 hW
  exact isCompact_iff_compactSpace.mp h

/-- If `Y` is proper over `S` and `W` is quasi-compact, then `X'` is quasi-compact. -/
theorem compactSpace_chowCoverObj
    (hYo : _root_.AlgebraicGeometry.IsProper (B.inclusion.map Yo.hom))
    (hWc : CompactSpace ((BigFppfOver.toScheme B S hS).obj Wch)) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj
      (chowCoverObj B S hS X Wch c hc hsep Yo j n V e hj)) :=
  compactSpace_unionPreimageObj B S hS _ _ _
    (fun i ↦ quasiCompact_chowProj B S hS X Wch c hc hsep Yo j n V e hYo i)
    (isCompact_chartOpensRange B S hS Wch Yo j hj hWc)

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (R : CommRingCat.{u}) (hR : B.Contains (Spec R))

/-- Let `S` be affine, `Y` H-projective over `S` and `W` quasi-compact. Then `X'` is
H-quasi-projective over `S`. -/
theorem isHQuasiProjective_chowCoverObj_hom (X : AlgebraicSpaces B (Spec R) hR)
    (Wch : BigFppfOver B (Spec R) hR) (c : yoneda.obj Wch ⟶ X.obj)
    (hc : IsEtale B (Spec R) hR c) (hsep : IsSeparated B (Spec R) hR c)
    (Yo : BigFppfOver B (Spec R) hR) (j : Wch ⟶ Yo) (n : ℕ)
    (V : BigFppfOver B (Spec R) hR)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B (Spec R) hR X
      (SpacesEtale.diagonalComplement B (Spec R) hR X
        (SpacesEtale.chartObj B (Spec R) hR X Wch c hc) (n + 1) hsep)).obj)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B (Spec R) hR).map j))
    (hYo : IsProjectiveMorphism (B.inclusion.map Yo.hom))
    (hWc : CompactSpace ((BigFppfOver.toScheme B (Spec R) hR).obj Wch)) :
    IsHQuasiProjective (B.inclusion.map
      (chowCoverObj B (Spec R) hR X Wch c hc hsep Yo j n V e hj).hom) := by
  have hXc := compactSpace_chowCoverObj B (Spec R) hR X Wch c hc hsep Yo j n V e hj
    (isProper_of_isProjectiveMorphism _ hYo) hWc
  have hXc' : CompactSpace
      (unionPreimageOpens B (Spec R) hR (chowImageObj B (Spec R) hR X Wch c hc hsep Yo j n V e)
        (chowProj B (Spec R) hR X Wch c hc hsep Yo j n V e)
        (chartOpensRange B (Spec R) hR j hj)).toScheme := hXc
  have := hXc'
  have hq := isProjectiveMorphism_chowImageObj_hom B (Spec R) hR X Wch c hc hsep Yo j n V e hYo
  rw [show B.inclusion.map (chowCoverObj B (Spec R) hR X Wch c hc hsep Yo j n V e hj).hom =
      (unionPreimageOpens B (Spec R) hR (chowImageObj B (Spec R) hR X Wch c hc hsep Yo j n V e)
          (chowProj B (Spec R) hR X Wch c hc hsep Yo j n V e)
          (chartOpensRange B (Spec R) hR j hj)).ι ≫
        B.inclusion.map (chowImageObj B (Spec R) hR X Wch c hc hsep Yo j n V e).hom from rfl]
  exact isHQuasiProjective_of_compactSpace_comp_toSpec
    (unionPreimageOpens B (Spec R) hR (chowImageObj B (Spec R) hR X Wch c hc hsep Yo j n V e)
      (chowProj B (Spec R) hR X Wch c hc hsep Yo j n V e)
      (chartOpensRange B (Spec R) hR j hj)).ι
    (B.inclusion.map (chowImageObj B (Spec R) hR X Wch c hc hsep Yo j n V e).hom) hq

/-- If `V` is quasi-compact and `Y` is projective over `Spec A`, then the morphism from `V` to the
fibre product of `n + 1` copies of `Y` is quasi-compact. -/
theorem quasiCompact_chowToOverProd (B : BigFppfSite.{u}) (A : CommRingCat.{u})
    (hA : B.Contains (Spec A)) (X : AlgebraicSpaces B (Spec A) hA) (Wch : BigFppfOver B (Spec A) hA)
    (c : yoneda.obj Wch ⟶ X.obj) (hc : IsEtale B (Spec A) hA c)
    (hsep : IsSeparated B (Spec A) hA c) (Yo : BigFppfOver B (Spec A) hA) (j : Wch ⟶ Yo) (n : ℕ)
    (V : BigFppfOver B (Spec A) hA)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B (Spec A) hA X
      (SpacesEtale.diagonalComplement B (Spec A) hA X
        (SpacesEtale.chartObj B (Spec A) hA X Wch c hc) (n + 1) hsep)).obj)
    (hYo : IsProjectiveMorphism (B.inclusion.map Yo.hom))
    (hVc : CompactSpace ((BigFppfOver.toScheme B (Spec A) hA).obj V)) :
    AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B (Spec A) hA).map
      (chowToOverProd B (Spec A) hA X Wch c hc hsep Yo j n V e)) := by
  have := (isProper_of_isProjectiveMorphism _ (isProjectiveMorphism_overProdObj_hom B (Spec A) hA
    (fun _ : Fin (n + 1) ↦ Yo) fun _ ↦ hYo)).toIsSeparated
  have : QuasiSeparatedSpace (B.inclusion.obj (B.obj hA)) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec A))
  have : QuasiSeparatedSpace ((BigFppfOver.toScheme B (Spec A) hA).obj
      (overProdObj B (Spec A) hA (fun _ : Fin (n + 1) ↦ Yo))) :=
    quasiSeparatedSpace_of_quasiSeparated
      (B.inclusion.map (overProdObj B (Spec A) hA (fun _ : Fin (n + 1) ↦ Yo)).hom)
  exact quasiCompact_of_compactSpace _

/-- Let `S` be affine, `X` separated over `S`, `W` quasi-compact, `W ⟶ X` surjective, `Y`
H-projective over `S` and `V` quasi-compact. If `n + 1` distinct lifts of a field-valued point of
`X` to `W` are always all its lifts, then `X' ⟶ X` is proper and `X'` is H-quasi-projective over
`S`. -/
theorem isProper_and_isHQuasiProjective_chowCoverHom (X : AlgebraicSpaces B (Spec R) hR)
    (Wch : BigFppfOver B (Spec R) hR) (c : yoneda.obj Wch ⟶ X.obj)
    (hc : IsEtale B (Spec R) hR c) (hsep : IsSeparated B (Spec R) hR c)
    (Yo : BigFppfOver B (Spec R) hR) (j : Wch ⟶ Yo) (n : ℕ) (V : BigFppfOver B (Spec R) hR)
    (e : yoneda.obj V ≅ (SpacesEtale.underlying B (Spec R) hR X
      (SpacesEtale.diagonalComplement B (Spec R) hR X
        (SpacesEtale.chartObj B (Spec R) hR X Wch c hc) (n + 1) hsep)).obj)
    (hj : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B (Spec R) hR).map j))
    (hcs : IsSurjective B (Spec R) hR c)
    (hYo : IsProjectiveMorphism (B.inclusion.map Yo.hom))
    (hWc : CompactSpace ((BigFppfOver.toScheme B (Spec R) hR).obj Wch))
    (hXsep : IsSeparated B (Spec R) hR ((isTerminalYonedaTerminalObj B (Spec R) hR).from X.obj))
    (hVc : CompactSpace ((BigFppfOver.toScheme B (Spec R) hR).obj V))
    (hmatch : ∀ (K' : Type u) (_ : Field K') (T' : BigFppfOver B (Spec R) hR)
      (_ : (BigFppfOver.toScheme B (Spec R) hR).obj T' ≅ Spec (CommRingCat.of K'))
      (ξ : yoneda.obj T' ⟶ X.obj) (w : Fin (n + 1) → (T' ⟶ Wch)),
      (∀ k, yoneda.map (w k) ≫ c = ξ) → Function.Injective w →
        ∀ v : T' ⟶ Wch, yoneda.map v ≫ c = ξ → ∃ k, v = w k)
    (rho : ∀ i : Fin (n + 1), preimageObj B (Spec R) hR
      (chowImageObj B (Spec R) hR X Wch c hc hsep Yo j n V e)
      (chowProj B (Spec R) hR X Wch c hc hsep Yo j n V e)
      (chartOpensRange B (Spec R) hR j hj) i ⟶ Wch)
    (hrho : ∀ i, chowDenseLift B (Spec R) hR X Wch c hc hsep Yo j n V e hj i ≫ rho i =
      SpacesEtale.diagonalComplementProj B (Spec R) hR X Wch c hc hsep (n + 1) V e i)
    (psi : yoneda.obj (chowCoverObj B (Spec R) hR X Wch c hc hsep Yo j n V e hj) ⟶ X.obj)
    (hpsi : ∀ i, yoneda.map (chowCoverIncl B (Spec R) hR X Wch c hc hsep Yo j n V e hj i) ≫ psi =
      yoneda.map (rho i) ≫ c)
    (i0 : Fin (n + 1)) :
    IsProper B (Spec R) hR psi ∧
      IsHQuasiProjective
        (B.inclusion.map (chowCoverObj B (Spec R) hR X Wch c hc hsep Yo j n V e hj).hom) :=
  have hqp := isHQuasiProjective_chowCoverObj_hom B R hR X Wch c hc hsep Yo j n V e hj hYo hWc
  have := hqp.isSeparated
  have : QuasiSeparatedSpace (B.inclusion.obj (B.obj hR)) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec R))
  ⟨isProper_chowCoverHom B (Spec R) hR X Wch c hc hsep Yo j n V e hj hcs
      (isProper_of_isProjectiveMorphism _ hYo) hXsep
      (quasiCompact_chowToOverProd B R hR X Wch c hc hsep Yo j n V e hYo hVc) hVc
      (quasiSeparatedSpace_of_quasiSeparated
        (B.inclusion.map (chowCoverObj B (Spec R) hR X Wch c hc hsep Yo j n V e hj).hom))
      hqp hmatch rho hrho psi hpsi i0,
    hqp⟩

end AlgebraicGeometry.Space

end
