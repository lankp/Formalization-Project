/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineFdRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleBijection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The morphism given by a quadruple is natural

Let `S` be an affine scheme, `𝒜` a quasi-coherent graded algebra on `S`, `A = Γ(S, 𝒜)` and `d ≥ 1`.
The bijection of `F_d(T)` with the morphisms from `T` to the open `U_d` of `Proj A` is natural in
`T`: `U_d` represents `F_d`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullbackSectionHom_top_eq_pullbackUnit`: the two
  descriptions of the inverse image of a global section agree.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.veroneseSections_pullback`: the triple of the
  inverse image of a quadruple is the inverse image of its triple.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.classifyingHomOfClass_pullback`: the
  morphism `T ⟶ U_d` given by a class is natural in `T`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry DCAG.RingedSpace
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare powCompare_hom_app_inv_app
  powCompare_inv_app_hom_app)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso
  top_le_preimage_top)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### The inverse image of a global section -/

/-- The inverse image of a global section of `M` under a morphism of schemes `g` is its image under
the unit of the adjunction of `g^*` and `g_*` for sheaves of modules on ringed spaces. -/
theorem pullbackSectionHom_top_eq_pullbackUnit {T' T : Scheme.{u}} (g : T' ⟶ T)
    (M : T.Modules) (x : M.val.obj (op (⊤ : Opens T.toRingedSpace.carrier))) :
    (AlgebraicGeometry.pullbackSectionHom g M ⊤ ⊤ (top_le_preimage_top g) x :
      ((Scheme.Modules.pullback g).obj M).val.obj (op (⊤ : Opens T'.toRingedSpace.carrier)))
      = pullbackUnit (ringedSpaceHom g) M (op (⊤ : Opens T.toRingedSpace.carrier)) x := by
  change ((Scheme.Modules.pullback g).obj M).presheaf.map _ _ = _
  rw [show (homOfLE (top_le_preimage_top g)).op = 𝟙 _ from Subsingleton.elim _ _]
  exact congr($(((Scheme.Modules.pullback g).obj M).presheaf.map_id _) _)

/-- The composite of two morphisms of sheaves of modules on a section. -/
private theorem comp_val_app_apply {T : Scheme.{u}} {M N P : T.Modules} (a : M ⟶ N) (b : N ⟶ P)
    (U : (Opens T.toRingedSpace.carrier)ᵒᵖ) (z : M.val.obj U) :
    (a ≫ b).val.app U z = b.val.app U (a.val.app U z) :=
  rfl

/-! ### The naturality of the Veronese family in the test scheme -/

section Naturality

variable {T' T S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {d : ℕ}
  {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]

/-- The inverse image of a global section of `L^{⊗n}`, as a section of `(g^*L)^{⊗n}`, is the image
under the unit of the adjunction, under the isomorphism `g^*(L^{⊗n}) ≅ (g^*L)^{⊗n}`. -/
theorem pullSection_eq_pullbackUnit (g : T' ⟶ T) (n : ℕ) (w : Γ(tensorPow L n, ⊤)) :
    pullSection g L n w
      = (pullbackNatTensorPowIso g L n).inv.app ⊤
          (pullbackUnit (ringedSpaceHom g) (tensorPow L n : T.Modules)
            (op (⊤ : Opens T.toRingedSpace.carrier)) w) :=
  congrArg (fun z ↦ (pullbackNatTensorPowIso g L n).inv.app ⊤ z)
    (pullbackSectionHom_top_eq_pullbackUnit g (tensorPow L n) w)

/-- The isomorphism of the two descriptions of the `n`-th tensor power commutes with the isomorphism
`g^*(L^{⊗n}) ≅ (g^*L)^{⊗n}`, on global sections. -/
private theorem powCompare_hom_app_pullbackNatTensorPowIso_inv (g : T' ⟶ T) (n : ℕ)
    (z : ((Scheme.Modules.pullback g).obj (tensorPow L n)).val.obj
      (op (⊤ : Opens T'.toRingedSpace.carrier))) :
    (powCompare (LaurentPullback.pullbackModule g L) n).hom.app ⊤
        ((pullbackNatTensorPowIso g L n).inv.app ⊤ z)
      = (laurentPullback g L (n : ℤ)).val.app (op (⊤ : Opens T'.toRingedSpace.carrier))
          (((Scheme.Modules.pullback g).map (powCompare L n).hom).val.app
            (op (⊤ : Opens T'.toRingedSpace.carrier)) z) :=
  (comp_val_app_apply (pullbackNatTensorPowIso g L n).inv
      (powCompare (LaurentPullback.pullbackModule g L) n).hom
      (op (⊤ : Opens T'.toRingedSpace.carrier)) z).symm.trans
    ((congrArg (fun φ : (Scheme.Modules.pullback g).obj (tensorPow L n) ⟶
          (laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ) =>
        φ.val.app (op (⊤ : Opens T'.toRingedSpace.carrier)) z)
      (pullPowCompare_eq_powComparePull g L n)).trans
      (comp_val_app_apply ((Scheme.Modules.pullback g).map (powCompare L n).hom)
        (laurentPullback g L (n : ℤ)) (op (⊤ : Opens T'.toRingedSpace.carrier)) z))

/-- The isomorphism of the two descriptions of the `n`-th tensor power commutes with the inverse
image of global sections. -/
private theorem pullbackUnit_app_powCompare_hom (g : T' ⟶ T) (n : ℕ)
    (w : Γ(tensorPow L n, ⊤)) :
    ((Scheme.Modules.pullback g).map (powCompare L n).hom).val.app
        (op (⊤ : Opens T'.toRingedSpace.carrier))
        (pullbackUnit (ringedSpaceHom g) (tensorPow L n : T.Modules)
          (op (⊤ : Opens T.toRingedSpace.carrier)) w)
      = pullbackUnit (ringedSpaceHom g) ((laurent L).piece (n : ℤ))
          (op (⊤ : Opens T.toRingedSpace.carrier)) ((powCompare L n).hom.app ⊤ w) :=
  pullbackUnit_naturality (f := ringedSpaceHom g) (powCompare L n).hom
    (op (⊤ : Opens T.toRingedSpace.carrier)) w

/-- The map from the elements of degree `n d` of `A` to the sections of `(g^*L)^{⊗n}` given by the
inverse image of `ψ` is the inverse image of the map given by `ψ`. -/
theorem veroneseRaw_pullback (ψ : Twisting f (situationAlgebra B) (d : ℤ) L)
    (g : T' ⟶ T) (n : ℕ) (x : B.sectionPieces ⊤ (n * d)) :
    veroneseRaw (ψ.pullback g) n x = pullSection g L n (veroneseRaw ψ n x) := by
  have hA : (ψ.pullback g).globalSectionHom (n : ℤ) x
      = (powCompare (LaurentPullback.pullbackModule g L) n).hom.app ⊤
          ((pullbackNatTensorPowIso g L n).inv.app ⊤
            (pullbackUnit (ringedSpaceHom g) (tensorPow L n : T.Modules)
              (op (⊤ : Opens T.toRingedSpace.carrier)) (veroneseRaw ψ n x))) :=
    (Twisting.globalSectionHom_pullback ψ g (n : ℤ) x).trans
      ((congrArg (fun z ↦ (laurentPullback g L (n : ℤ)).val.app
            (op (⊤ : Opens T'.toRingedSpace.carrier)) z)
          ((congrArg (fun u ↦ pullbackUnit (ringedSpaceHom g) ((laurent L).piece (n : ℤ))
                (op (⊤ : Opens T.toRingedSpace.carrier)) u)
              (powCompare_hom_app_inv_app L n (ψ.globalSectionHom (n : ℤ) x)).symm).trans
            (pullbackUnit_app_powCompare_hom g n (veroneseRaw ψ n x)).symm)).trans
        (powCompare_hom_app_pullbackNatTensorPowIso_inv g n _).symm)
  exact (congrArg (fun z ↦ (powCompare (LaurentPullback.pullbackModule g L) n).inv.app ⊤ z)
      hA).trans
    ((powCompare_inv_app_hom_app (LaurentPullback.pullbackModule g L) n _).trans
      (pullSection_eq_pullbackUnit g n (veroneseRaw ψ n x)).symm)

/-- A family of maps of a triple is determined by its components. -/
private theorem veroneseSections_ext {Y : Scheme.{u}} {N : Y.Modules}
    {X Z : VeroneseSections (B.grading (⊤ : S.Opens)) d N}
    (h : ∀ n, X.toFun n = Z.toFun n) : X = Z := by
  cases X with
  | mk tx hx =>
    cases Z with
    | mk ty hy =>
      have htx : tx = ty := funext h
      subst htx
      rfl

/-- The triple of the inverse image of a quadruple is the inverse image of its triple. -/
theorem veroneseSections_pullback (ψ : Twisting f (situationAlgebra B) (d : ℤ) L)
    (g : T' ⟶ T) :
    veroneseSections (ψ.pullback g)
      = ProjTriplePullback.pullbackSections (B.grading (⊤ : S.Opens)) (veroneseSections ψ) g :=
  veroneseSections_ext fun n ↦ AddMonoidHom.ext fun a ↦
    veroneseRaw_pullback ψ g n ((a : B.sectionRing ⊤) (n * d))

end Naturality

/-! ### `F_d` is represented by `U_d` -/

section Representable

variable {T' T S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {k : ℕ}

/-- Equal triples give equal morphisms to `U_d`. -/
private theorem classifyingHom_congr {Y : Scheme.{u}} {N : Y.Modules}
    [DCAG.Ample.IsInvertibleModule Y N]
    (hk : 0 < k) {χ χ' : VeroneseSections (B.grading (⊤ : S.Opens)) k N} (h : χ = χ')
    (hg : ⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen Y N (psiSection (B.grading (⊤ : S.Opens)) χ g) = ⊤)
    (hg' : ⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen Y N (psiSection (B.grading (⊤ : S.Opens)) χ' g) = ⊤) :
    DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
          (B.grading (⊤ : S.Opens)) hk χ hg
      = DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
          (B.grading (⊤ : S.Opens)) hk χ' hg' := by
  subst h
  rfl

/-- The morphism to `U_d` given by the inverse image of a quadruple under `g` is the composite of
`g` with the morphism given by the quadruple. -/
theorem Quadruple.classifyingHom_pullback [IsAffine S] (hk : 0 < k)
    (P : Quadruple f (situationAlgebra B) (k : ℤ)) (g : T' ⟶ T) :
    Quadruple.classifyingHom hk B.isQuasicoherent (P.pullback g)
      = g ≫ Quadruple.classifyingHom hk B.isQuasicoherent P :=
  (classifyingHom_congr hk (veroneseSections_pullback P.twisting g)
      (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent (P.pullback g))
      (ProjTriplePullback.iSup_nonvanishingOpen_pullbackSections (B.grading (⊤ : S.Opens))
        (veroneseSections P.twisting) g
        (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent P))).trans
    (ProjClassifyingPullback.classifyingHom_pullbackSections (B.grading (⊤ : S.Opens)) hk
      (veroneseSections P.twisting)
      (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top B.isQuasicoherent P) g)

/-- The map `F_d(T) ⟶ Mor(T, U_d)` is natural in `T`. -/
theorem Quadruple.classifyingHomOfClass_pullback [IsAffine S] (hk : 0 < k)
    (g : T' ⟶ T)
    (ξ : Fd (situationAlgebra B) (k : ℤ) T) :
    Quadruple.classifyingHomOfClass hk B.isQuasicoherent (Fd.pullback g ξ).2
      = g ≫ Quadruple.classifyingHomOfClass hk B.isQuasicoherent ξ.2 := by
  obtain ⟨h, q⟩ := ξ
  induction q using Quotient.ind with
  | _ P => exact Quadruple.classifyingHom_pullback hk P g

end Representable

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
