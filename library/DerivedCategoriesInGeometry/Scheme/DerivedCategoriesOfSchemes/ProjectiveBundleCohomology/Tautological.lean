/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/Tautological.lean,
StacksFrontier/AlgebraicGeometry/Perfect/ResolutionPropertyRelativelyAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: with the lemmas on stalks of the second file that this library needs; names of
modules.
-/
module

import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
import Preliminaries.SheavesOfModules.StalkRestrictOpen
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.LocalModel
public import SchemeTheory.ConstructionsOfSchemes.ProjKoszulComplex.TwistStalk
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import SchemeTheory.Divisors.TwistDegreeOne
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.TwistStalkModule

/-!
# The tautological surjection on a projective bundle

Let `π : 𝐏(E) ⟶ S` be the projective bundle of an `𝒪_S`-module `E`, with twists given by a
`DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData`. The degree-one generator
`E ≅ Sym¹(E)` followed by the canonical map `Sym¹(E) ⟶ π_* 𝒪_{𝐏(E)}(1)` of Tag 01NR is, by
adjunction, a morphism `π^* E ⟶ 𝒪_{𝐏(E)}(1)`. It is an epimorphism: at a point of `𝐏(E)` over an
affine open of `S`, the twist `𝒪(1)` is generated at that point by the image of a degree-one
section of `Sym(E)` which does not vanish there.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.tautologicalMap`: `π^* E ⟶ 𝒪_{𝐏(E)}(1)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.epi_tautologicalMap`: **the tautological
  map is an epimorphism.**
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistGrading degreeSection)
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

section Stalks

open scoped DCAG.ModuleStalk

variable {X Y : Scheme.{u}}

section Restrict

variable {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {M N : X.Modules} (x : U)

/-- The comparison of stalks of a restriction along an open immersion is natural in the module. -/
private theorem restrictStalkNatIso_hom_app_map (φ : M ⟶ N) (z) :
    ((Scheme.Modules.restrictStalkNatIso j x).hom.app N).hom
        (((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
          ((Scheme.Modules.restrictFunctor j).map φ)).hom z) =
      ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom
        (((Scheme.Modules.restrictStalkNatIso j x).hom.app M).hom z) :=
  ConcreteCategory.congr_hom ((Scheme.Modules.restrictStalkNatIso j x).hom.naturality φ) z

/-- A morphism of `𝒪_X`-modules surjective on the stalk at `x` of its restriction along an open
immersion is surjective on the stalk at the image of `x`. -/
private theorem surjective_stalk_of_restrict (φ : M ⟶ N)
    (h : Function.Surjective ((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
            ((Scheme.Modules.restrictFunctor j).map φ)).hom) :
    Function.Surjective ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom := by
  intro y
  obtain ⟨ζ, hζ⟩ := (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso j x).hom.app N)).2 y
  obtain ⟨ξ, hξ⟩ := h ζ
  exact ⟨((Scheme.Modules.restrictStalkNatIso j x).hom.app M).hom ξ,
    (restrictStalkNatIso_hom_app_map j x φ ξ).symm.trans
      ((congrArg ((Scheme.Modules.restrictStalkNatIso j x).hom.app N).hom hξ).trans hζ)⟩

/-- A section of `N` over the image of an open whose germ lies in the range of the stalk map of
`φ` has, read as a section of the restriction of `N`, its germ in the range of the stalk map of
the restriction of `φ`. -/
private theorem mem_range_restrict_germ (φ : M ⟶ N) (W : U.Opens) (hw : x ∈ W)
    (s : Γ((Scheme.Modules.restrictFunctor j).obj N, W))
    (h : (TopCat.Presheaf.germ N.presheaf (j ''ᵁ W) (j.base x) (by simpa using hw)).hom s ∈
      Set.range ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom) :
    (TopCat.Presheaf.germ ((Scheme.Modules.restrictFunctor j).obj N).val.presheaf W x hw).hom s ∈
      Set.range ((SheafOfModules.stalkFunctor U.ringCatSheaf x).map
        ((Scheme.Modules.restrictFunctor j).map φ)).hom := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨ξ, hξ⟩ := (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso j x).hom.app M)).2 η
  refine ⟨ξ, (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso j x).hom.app N)).1 ?_⟩
  exact (restrictStalkNatIso_hom_app_map j x φ ξ).trans
    ((congrArg ((SheafOfModules.stalkFunctor X.ringCatSheaf (j.base x)).map φ).hom hξ).trans
      (hη.trans (ConcreteCategory.congr_hom
        (Scheme.Modules.germ_restrictStalkNatIso_hom_app j x N (U := W) hw) s).symm))

end Restrict

/-- For an epimorphism `q : E' ⟶ E` and `e : E ⟶ H`, the image under `e` of a section of `E` is,
near each point, the image under `q ≫ e` of a section of `E'`. -/
private theorem exists_map_app_eq_app_of_epi {E' E H : Y.Modules} (q : E' ⟶ E) [Epi q]
    (e : E ⟶ H) (V : Y.Opens) (a : Γ(E, V)) (y : Y) (hy : y ∈ V) :
    ∃ (W : Y.Opens) (_ : y ∈ W) (i : W ⟶ V) (b : Γ(E', W)),
      H.presheaf.map i.op (e.app V a) = (q ≫ e).app W b := by
  obtain ⟨b, hb⟩ := (epi_iff_stalk_surjective Y.ringCatSheaf q).mp ‹Epi q› y
      ((TopCat.Presheaf.germ E.presheaf V y hy).hom a)
  obtain ⟨W, hyW, a', ha'⟩ := TopCat.Presheaf.exists_germ_eq E'.presheaf b
  have h : (TopCat.Presheaf.germ H.presheaf W y hyW).hom ((q ≫ e).app W a') =
      (TopCat.Presheaf.germ H.presheaf V y hy).hom (e.app V a) :=
    (DCAG.SheafOfModules.stalkFunctor_map_germ_apply y (q ≫ e) W hyW a').symm.trans
      ((ConcreteCategory.congr_hom ((SheafOfModules.stalkFunctor Y.ringCatSheaf y).map_comp q e)
          ((TopCat.Presheaf.germ E'.presheaf W y hyW).hom a')).trans
        ((congrArg (fun w => ((SheafOfModules.stalkFunctor Y.ringCatSheaf y).map e).hom w)
          ((congrArg (fun w => ((SheafOfModules.stalkFunctor Y.ringCatSheaf y).map q).hom w)
            ha').trans hb)).trans (DCAG.SheafOfModules.stalkFunctor_map_germ_apply y e V hy a)))
  obtain ⟨W', hyW', iW, iV, heq⟩ := TopCat.Presheaf.germ_eq H.presheaf y hyW hy
    ((q ≫ e).app W a') (e.app V a) h
  exact ⟨W', hyW', iV, E'.presheaf.map iW.op a', heq.symm.trans
    (ConcreteCategory.congr_hom ((q ≫ e).mapPresheaf.naturality iW.op) a').symm⟩

/-- For an epimorphism `q` of `𝒪_Y`-modules and `e : E ⟶ f_*G`, the germ at a point of `X` of a
section of `G` in the image of `e` lies in the range of the stalk map of the transpose of `q ≫ e`
along `pullback f ⊣ pushforward f`. -/
private theorem mem_range_stalk_pushforward (f : X ⟶ Y) {E' E : Y.Modules} {G : X.Modules}
    (q : E' ⟶ E) [Epi q] (e : E ⟶ (Scheme.Modules.pushforward f).obj G)
    (V : Y.Opens) (a : Γ(E, V)) (x : X) (hx : f.base x ∈ V) :
    (TopCat.Presheaf.germ G.presheaf (f ⁻¹ᵁ V) x hx).hom (e.app V a) ∈
      Set.range ((SheafOfModules.stalkFunctor X.ringCatSheaf x).map
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E' G).symm (q ≫ e))).hom := by
  have hunit : q ≫ e = (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E' ≫
      (Scheme.Modules.pushforward f).map
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E' G).symm (q ≫ e)) :=
    (Equiv.apply_symm_apply _ _).symm.trans (Adjunction.homEquiv_unit _ _ _ _)
  obtain ⟨W, hW, i, b, hb⟩ := exists_map_app_eq_app_of_epi q e V a (f.base x) hx
  let c := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E').app W b
  have hc : (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E' G).symm
      (q ≫ e)).app (f ⁻¹ᵁ W) c = (q ≫ e).app W b :=
    (congrArg (fun ψ => Scheme.Modules.Hom.app ψ W b) hunit).symm
  refine ⟨(TopCat.Presheaf.germ ((Scheme.Modules.pullback f).obj E').presheaf (f ⁻¹ᵁ W) x
    hW).hom c, (DCAG.SheafOfModules.stalkFunctor_map_germ_apply x _ (f ⁻¹ᵁ W) hW c).trans ?_⟩
  refine (congrArg (TopCat.Presheaf.germ G.presheaf (f ⁻¹ᵁ W) x hW).hom
    (hc.trans hb.symm)).trans ?_
  exact TopCat.Presheaf.germ_res_apply G.presheaf
    ((TopologicalSpace.Opens.map f.base).map i) x hW (e.app V a)

end Stalks

section Absolute

variable {S : Type u} {σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- **A degree-one element not vanishing at `x` generates `𝒪(1)` at `x`.** Every germ at `x` of
`𝒪_{Proj 𝒮}(1)` is a multiple of the germ of the canonical section of `f`. -/
public theorem exists_smul_germ_degreeSection {f : S} (hf : f ∈ 𝒮 1)
    {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal)
    (z : DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafStalk 𝒮
      (twistGrading (S := S) 𝒮 ((1 : ℕ) : ℤ)) x) :
    ∃ c : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x,
      z = c • DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafGerm 𝒮
        (twistGrading (S := S) 𝒮 ((1 : ℕ) : ℤ)) x ⊤ trivial (degreeSection 𝒮 1 ⟨f, hf⟩) := by
  set e := DCAG.AlgebraicGeometry.ProjKoszulComplex.twistingSheafStalkEquiv 𝒮 hf hx
    ((1 : ℕ) : ℤ)
  set g := DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafGerm 𝒮
    (twistGrading (S := S) 𝒮 ((1 : ℕ) : ℤ)) x ⊤ trivial (degreeSection 𝒮 1 ⟨f, hf⟩)
  have hg : e g = 1 := by
    refine (Proj.stalkIso' 𝒮 x).injective ?_
    refine HomogeneousLocalization.val_injective _ ?_
    rw [map_one, HomogeneousLocalization.val_one]
    refine (DCAG.AlgebraicGeometry.ProjKoszulComplex.val_twistingSheafStalkEquiv_germ 𝒮 hf hx
      ((1 : ℕ) : ℤ) ⊤ trivial (degreeSection 𝒮 1 ⟨f, hf⟩) (m := f) (s := 1)
      (degreeSection_apply 𝒮 1 ⟨f, hf⟩ ⟨x, trivial⟩)).trans ?_
    rw [show (-((1 : ℕ) : ℤ)) = -((1 : ℕ) : ℤ) from rfl,
      DCAG.AlgebraicGeometry.ProjKoszulComplex.zpowFiber_neg_natCast]
    have h := DCAG.AlgebraicGeometry.ProjStalkGlobalSections.powFiberInv_mul_powFiber 𝒮 1 hx
    rwa [DCAG.AlgebraicGeometry.ProjStalkGlobalSections.powFiber, pow_one] at h
  refine ⟨e z, ?_⟩
  refine e.injective ?_
  rw [map_smul, hg, smul_eq_mul, mul_one]

/-- `exists_smul_germ_degreeSection` for the action of the `RingCat`-valued stalk of the
structure sheaf, which is the action the stalk functor of sheaves of modules uses. -/
public theorem exists_ringCat_smul_germ_degreeSection {f : S} (hf : f ∈ 𝒮 1)
    {x : ProjectiveSpectrum.top 𝒮} (hx : f ∉ x.asHomogeneousIdeal)
    (z : DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafStalk 𝒮
      (twistGrading (S := S) 𝒮 ((1 : ℕ) : ℤ)) x) :
    ∃ c : TopCat.Presheaf.stalk (C := RingCat.{u})
        ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj ⋙
          forget₂ CommRingCat.{u} RingCat.{u}) x,
      z = haveI :=
          (DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafStalkRingCatModule
            𝒮 (twistGrading (S := S) 𝒮 ((1 : ℕ) : ℤ)) x)
        c • DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafGerm 𝒮
          (twistGrading (S := S) 𝒮 ((1 : ℕ) : ℤ)) x ⊤ trivial
          (degreeSection 𝒮 1 ⟨f, hf⟩) := by
  obtain ⟨c, hc⟩ := exists_smul_germ_degreeSection 𝒮 hf hx z
  refine ⟨(SemilinearStalk.commStalkRingEquiv
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj x).symm c, ?_⟩
  rw [← DCAG.AlgebraicGeometry.ProjStalkGlobalSections.associatedModuleSheafStalk_ringCat_smul,
    RingEquiv.apply_symm_apply]
  exact hc

end Absolute

section Bundle

variable {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent]
  (hqc : DCAG.SymGraded.IsQuasicoherentPieces E)
  (D : TwistData (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc))

/-- **The tautological map `π^* E ⟶ 𝒪_{𝐏(E)}(1)`**: the adjoint transpose of the degree-one
generator `E ≅ Sym¹(E)` followed by the canonical map `Sym¹(E) ⟶ π_* 𝒪(1)` of Tag 01NR. -/
public def tautologicalMap :
    (Scheme.Modules.pullback
      (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).toBase).obj E ⟶
      D.algebra.piece ((1 : ℕ) : ℤ) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction
      (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).toBase).homEquiv E
      (D.algebra.piece ((1 : ℕ) : ℤ))).symm
    ((Scheme.Modules.symmetricAlgebraGenIso S E).hom ≫ D.ψ 1)

/-- The germ of a section transported along an equality of opens is the germ of the section. -/
public theorem germ_eqRec {X : Scheme.{u}} (G : X.Modules) {W W' : X.Opens} (h : W = W')
    (s : Γ(G, W)) (y : X) (hy : y ∈ W) (hy' : y ∈ W') :
    (TopCat.Presheaf.germ G.presheaf W' y hy').hom (h ▸ s) =
      (TopCat.Presheaf.germ G.presheaf W y hy).hom s := by
  subst h
  rfl

omit [E.IsQuasicoherent] in
/-- Over a chart, the image under `Sym¹(E) ⟶ π_* 𝒪(1)` of a section `b` of degree one is the
section of `𝒪(1)` on `Proj` that `b` gives. -/
private theorem chartIso_hom_app_ψ {V : S.Opens} (hVa : IsAffineOpen V)
    {z : (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V 1}
    {b : (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).sectionPieces V 1}
    (hb : DirectSum.of ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).sectionPieces V) 1 b = z) :
    let s'' : Γ(D.algebra.piece ((1 : ℕ) : ℤ),
        (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa ''ᵁ ⊤) :=
      (D.chartData.chart_range V hVa).symm ▸ ((D.ψ 1).app V b)
    let s' : Γ((Scheme.Modules.restrictFunctor
        ((relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa)).obj
          (D.algebra.piece ((1 : ℕ) : ℤ)), ⊤) := s''
    (D.chartData.chartIso V hVa ((1 : ℕ) : ℤ)).hom.val.app (op ⊤) s' =
      degreeSection ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V) 1 z := by
  intro s'' s'
  have h2 : s' = (D.chartData.chartIso V hVa ((1 : ℕ) : ℤ)).inv.val.app (op ⊤)
      (degreeSection ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V) 1
        ⟨DirectSum.of ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).sectionPieces V) 1 b,
          (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).of_mem_grading V b⟩) :=
    (D.ψ_chart V hVa 1 b).symm
  have hz' : (⟨DirectSum.of ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).sectionPieces V)
      1 b, (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).of_mem_grading V b⟩ :
      (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V 1) = z := Subtype.ext hb
  rw [h2, hz']
  have := congrArg (fun φ => (φ.val.app (op ⊤)).hom
    (degreeSection ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V) 1 z))
    (D.chartData.chartIso V hVa ((1 : ℕ) : ℤ)).inv_hom_id
  exact this

/-- If `g` is injective and `g y` is a multiple of `g (f t)`, then `y` is in the image of `f`. -/
private theorem exists_map_eq_of_map_eq_smul {R M N P : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : M →ₗ[R] N)
    (g : N →ₗ[R] P) (hg : Function.Injective g) {y : N} {t : M} {r : R}
    (h : g y = r • g (f t)) : ∃ a, f a = y :=
  ⟨r • t, hg (by rw [map_smul, map_smul, h])⟩

omit [E.IsQuasicoherent] in
/-- The stalk of `𝒪(1)` at a point of a chart of `𝐏(E)` over which the section `b` of `Sym¹(E)` does
not vanish is generated by the image of `b`. -/
private theorem surjective_stalk_restrict_tautologicalMap {V : S.Opens} (hVa : IsAffineOpen V)
    [IsOpenImmersion ((relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa)]
    (x' : AlgebraicGeometry.Proj ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V))
    (hxV : (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).toBase.base
      (((relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa).base x') ∈ V)
    {z : (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V 1}
    (hz : z.1 ∉ x'.asHomogeneousIdeal) :
    Function.Surjective ((SheafOfModules.stalkFunctor _ x').map
      ((Scheme.Modules.restrictFunctor
        ((relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa)).map
          (tautologicalMap E hqc D))).hom := by
  obtain ⟨b, hb⟩ := ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).mem_grading_iff V z.1).mp z.2
  have hrange := @mem_range_stalk_pushforward _ _ _ _ _ _
    (Scheme.Modules.symmetricAlgebraGenIso S E).hom
    (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) (D.ψ 1) V b _ hxV
  let s'' : Γ(D.algebra.piece ((1 : ℕ) : ℤ),
      (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa ''ᵁ ⊤) :=
    (D.chartData.chart_range V hVa).symm ▸ ((D.ψ 1).app V b)
  let s' : Γ((Scheme.Modules.restrictFunctor
      ((relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa)).obj
        (D.algebra.piece ((1 : ℕ) : ℤ)), ⊤) := s''
  obtain ⟨t₀, ht₀⟩ := mem_range_restrict_germ _ x' (tautologicalMap E hqc D) ⊤ trivial s'
    (by
      exact germ_eqRec (D.algebra.piece ((1 : ℕ) : ℤ)) (D.chartData.chart_range V hVa).symm
        ((D.ψ 1).app V b) _ hxV (by simp) ▸ hrange)
  have hbij := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.stalkFunctor _ x').mapIso (D.chartData.chartIso V hVa ((1 : ℕ) : ℤ))).hom
  intro y
  obtain ⟨r, hr⟩ := exists_ringCat_smul_germ_degreeSection
    ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V) z.2 hz
    (((SheafOfModules.stalkFunctor _ x').map (D.chartData.chartIso V hVa ((1 : ℕ) : ℤ)).hom).hom y)
  let r' : TopCat.Presheaf.stalk (C := RingCat.{u}) (AlgebraicGeometry.Proj
      ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V)).ringCatSheaf.obj x' := r
  refine exists_map_eq_of_map_eq_smul _ _ hbij.1 (t := t₀) (r := r') <| hr.trans <|
    congrArg (fun w : ↑((SheafOfModules.stalkFunctor (AlgebraicGeometry.Proj
      ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V)).ringCatSheaf x').obj
        (twistingSheaf ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V)
          ((1 : ℕ) : ℤ))) => r' • w)
    (((congrArg _ ht₀).trans
      (DCAG.SheafOfModules.stalkFunctor_map_germ_apply x' _ ⊤ trivial s')).trans
        (congrArg _ (chartIso_hom_app_ψ E hqc D hVa hb))).symm

/-- **The tautological map is an epimorphism.** -/
public theorem epi_tautologicalMap : Epi (tautologicalMap E hqc D) := by
  refine (epi_iff_stalk_surjective _ _).mpr fun x => ?_
  obtain ⟨V, hV, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).toBase.base x ∈
      (⊤ : S.Opens) from trivial)
  have hVa : IsAffineOpen V := hV
  let := D.chartData.chart_isOpenImmersion V hVa
  have hx : x ∈ (relativeProj (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc)).chart V hVa ''ᵁ
      ⊤ := by
    rw [D.chartData.chart_range V hVa]; exact hxV
  obtain ⟨x', -, rfl⟩ := hx
  have hgen := DCAG.SymGraded.isGeneratedInDegreeOne_schemeSheafGradedAlgebra E V hVa
  have hcov := DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top
    ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V) hgen
  have hx'top : x' ∈ (⊤ : (AlgebraicGeometry.Proj
      ((DCAG.SymGraded.schemeSheafGradedAlgebra E hqc).grading V)).Opens) := trivial
  rw [← hcov] at hx'top
  obtain ⟨z, hz⟩ := Opens.mem_iSup.mp hx'top
  exact surjective_stalk_of_restrict _ x' _
    (surjective_stalk_restrict_tautologicalMap E hqc D hVa x' hxV hz)

end Bundle

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
