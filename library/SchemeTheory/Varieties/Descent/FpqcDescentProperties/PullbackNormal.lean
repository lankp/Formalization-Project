/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcDescentProperties/PullbackNormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.SetTheory.Pullback
public import SchemeTheory.Varieties.Geometrically.Normal
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import SchemeTheory.Varieties.Geometrically.NormalTFAE

/-!
# Fibre products of normal schemes over a field

The fibre product over a field of a geometrically normal scheme and a normal scheme is normal.

## Main results

* `AlgebraicGeometry.isNormal_pullback_of_isGeometricallyNormal`: the fibre product is normal.

## References

* [Stacks Project, Tag 06DG](https://stacks.math.columbia.edu/tag/06DG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Let `X` and `Y` be schemes over a field `k`, and let `U` and `V` be affine opens in them. The
sections of `X ×_k Y` over the product of `U` and `V` are `Γ(U, 𝒪_X) ⊗[k] Γ(V, 𝒪_Y)`. -/
private theorem nonempty_ringEquiv_sections {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) (U : X.affineOpens) (V : Y.affineOpens) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 le_top).hom.toAlgebra
    letI : Algebra k Γ(Y, V.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ V.1 le_top).hom.toAlgebra
    Nonempty (Γ(X, U.1) ⊗[k] Γ(Y, V.1) ≃+*
      Γ(pullback f g, pullback.fst f g ⁻¹ᵁ U.1 ⊓ pullback.snd f g ⁻¹ᵁ V.1)) := by
  let : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 le_top).hom.toAlgebra
  let : Algebra k Γ(Y, V.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ V.1 le_top).hom.toAlgebra
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  have : IsAffine (⊤ : (Spec (.of k)).Opens).toScheme := isAffineOpen_top _
  have h := isPushout_appTop_of_isPullback (Scheme.Hom.isPullback_resLE (.of_hasPullback f g)
    (US := ⊤) (UT := V.1) (UX := U.1) le_top le_top rfl)
  have h' : IsPushout (ofHom (algebraMap k Γ(X, U.1))) (ofHom (algebraMap k Γ(Y, V.1)))
      ((pullback.fst f g).appLE U.1 _ inf_le_left)
      ((pullback.snd f g).appLE V.1 _ inf_le_right) := by
    have aux {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k)) (T : Z.Opens) :
        (p.resLE ⊤ T le_top).appTop ≫ T.topIso.hom =
          ((⊤ : (Spec (.of k)).Opens).topIso ≪≫ Scheme.ΓSpecIso (.of k)).hom ≫
            (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ T le_top := by
      rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
      exact (arrowResLEAppIso p ⊤ T le_top).hom.w.symm
    exact h.of_iso _ U.1.topIso V.1.topIso (Scheme.Opens.topIso _) (aux f U.1) (aux g V.1)
      (arrowResLEAppIso (pullback.fst f g) U.1 _ inf_le_left).hom.w.symm
      (arrowResLEAppIso (pullback.snd f g) V.1 _ inf_le_right).hom.w.symm
  exact ⟨((isPushout_tensorProduct k _ _).isoIsPushout _ _ h').commRingCatIsoToRingEquiv⟩

/-- **Stacks Project, Tag 06DG.** The fibre product over a field of a geometrically normal
scheme and a normal scheme is normal. -/
@[stacks 06DG,
  ega "IV 6.14.1" "base = Spec of a field",
  ega "IV 21.14.4" "more general",
  ega "IV 7.3.9" "more general"]
theorem isNormal_pullback_of_isGeometricallyNormal {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (hX : IsGeometricallyNormal f) [IsNormal Y] :
    IsNormal (pullback f g : Scheme.{u}) := by
  let W (q : X.affineOpens × Y.affineOpens) : (pullback f g).affineOpens :=
    ⟨pullback.fst f g ⁻¹ᵁ q.1.1 ⊓ pullback.snd f g ⁻¹ᵁ q.2.1,
      haveI : IsAffine q.1.1.toScheme := q.1.2
      haveI : IsAffine q.2.1.toScheme := q.2.2
      haveI : IsAffine (⊤ : (Spec (.of k)).Opens).toScheme := isAffineOpen_top _
      isAffineOpen_inf_preimage f g (S₀ := ⊤) le_top le_top⟩
  have hW : IsOpenCover fun q ↦ (W q).1 := .mk <| eq_top_iff.2 fun z _ ↦ by
    obtain ⟨U, hU⟩ := Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top X).ge (Opens.mem_top (pullback.fst f g z)))
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top Y).ge (Opens.mem_top (pullback.snd f g z)))
    exact Opens.mem_iSup.mpr ⟨(U, V), hU, hV⟩
  have h := (isNormal_tfae (pullback f g)).out 3 1
  have hY : ∀ V : Y.affineOpens, IsNormalRing Γ(Y, V.1) := ((isNormal_tfae Y).out 1 2).mp ‹_›
  have hX := (geometricallyNormal_tfae k X f).out 1 5 |>.mp hX
  refine h.mp ⟨_, W, hW, fun q ↦ ?_⟩
  let : Algebra k Γ(X, q.1.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ q.1.1 le_top).hom.toAlgebra
  let : Algebra k Γ(Y, q.2.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ q.2.1 le_top).hom.toAlgebra
  have : Algebra.IsGeometricallyNormal k Γ(X, q.1.1) :=
    hX q.1
  obtain ⟨e⟩ := nonempty_ringEquiv_sections f g q.1 q.2
  exact IsNormalRing.congr e
    (Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_isNormalRing
      k Γ(X, q.1.1) Γ(Y, q.2.1) (hY q.2))

end AlgebraicGeometry

end
