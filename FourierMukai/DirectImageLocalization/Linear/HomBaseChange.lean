/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Properness.PerfectnessCoincide
public import FourierMukai.DirectImageLocalization.Koszul.Splitting
public import FourierMukai.DirectImageLocalization.Linear.Basic
public import FourierMukai.ForStacks.CategoryTheory.Adjunction.HomBaseChange
public import FourierMukai.ForStacks.Homology.Tor.HomUnitBaseChange
public import FourierMukai.Mates.TorIndependentOfFlat
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.GlobalDerivedHomBaseChangeIso

/-!
# Flat base change of groups of morphisms

Let `f : Y ⟶ Spec R` be a morphism from a Noetherian algebraic space, `R → R'` a flat ring
homomorphism and `q : Y' ⟶ Y` the base change.  For `A ∈ D^-_coh(Y)` and a bounded below object `C`
of `D_qc(Y)`, the derived pullback along `q` induces `R' ⊗_R Hom(A, C) ≅ Hom(Lq^*A, Lq^*C)`.

## Main results

* `FourierMukai.DirectImageLocalization.exists_linearEquiv_tensor_hom_pull`: that isomorphism.
* `FourierMukai.DirectImageLocalization.pull_map_mulNatTrans_app_of_comp_eq`: the functor `Lq^*`
  sends multiplication by `r ∈ R` to multiplication by the image of `r` in `R'`.

## References

* [Lan26m] P. Lank, Lemma 2.15.
* [Stacks] The Stacks Project, Tags 08IK, 08IP, 0E4S.

## Tags

flat base change, linear category, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange
open TensorProduct

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U U' : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')]
  {Y Y' : AlgebraicSpaces B S hS} (g : U' ⟶ U) (f : Y ⟶ Affine.space U) (f' : Y' ⟶ Affine.space U')
  (q : Y' ⟶ Y)

/-- The two ways around the square of left adjoints `Lf^*(-) ⊗^L B`. -/
private noncomputable def squareIso (w : q ≫ f = f' ≫ representedSpaceMap B S hS g)
    (A : D B S hS Y) :
    (representedAffineDerivedExtension B S hS g).functor ⋙
        (representedAffineDerivedAssociated B S hS U' ⋙ pull f') ⋙
          (smallEtaleDerivedTensor B S hS Y').flip.obj ((pull q).obj A) ≅
      ((representedAffineDerivedAssociated B S hS U ⋙ pull f) ⋙
        (smallEtaleDerivedTensor B S hS Y).flip.obj A) ⋙ pull q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (affineBaseDerivedSectionsSquareIso B S hS g f f' q w) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (Iso.refl _ ≪≫ (smallEtaleDerivedPullbackTensorRightIso q A).symm) ≪≫
          (Functor.associator _ _ _).symm

/-- The base change map for the identity on the left adjoints of the base, as the transpose of the
counit. -/
private theorem map_refl_eq {𝒞 𝒞' : Type*} [Category* 𝒞] [Category* 𝒞'] {L R : 𝒞 ⥤ 𝒞}
    {L' R' : 𝒞' ⥤ 𝒞'} (a : L ⊣ R) (a' : L' ⊣ R') {P : 𝒞 ⥤ 𝒞'} (μ : L ⋙ P ≅ P ⋙ L') (C : 𝒞) :
    Stacks.CategoryTheory.BaseChange.map a a' (Iso.refl _) μ C =
      a'.homEquiv _ _ (μ.inv.app (R.obj C) ≫ P.map (a.counit.app C)) :=
  (Stacks.CategoryTheory.BaseChange.map_eq _ _ _ _ _).trans
    (congrArg (a'.homEquiv _ _) (Category.id_comp _))

/-- The base change map for `- ⊗^L A` along the square is AxiomMath's map of Stacks 0E4S. -/
private theorem map_squareIso (w : q ≫ f = f' ≫ representedSpaceMap B S hS g)
    (A C : D B S hS Y) :
    Stacks.CategoryTheory.BaseChange.map
        ((affineBaseDerivedSectionsAdjunction B S hS f).comp
          (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y A))
        ((affineBaseDerivedSectionsAdjunction B S hS f').comp
          (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y' ((pull q).obj A)))
        (squareIso g f f' q w A) (Iso.refl _) C =
      globalDerivedHomBaseChangeMap B S hS g f f' q w A C := by
  have h₁ := map_refl_eq (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y A)
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y' ((pull q).obj A))
    (smallEtaleDerivedPullbackTensorRightIso q A) C
  have h₂ : smallEtaleDerivedPullbackSheafHomMap q A C =
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y' ((pull q).obj A)).homEquiv _ _
        ((smallEtaleDerivedPullbackTensorRightIso q A).inv.app _ ≫ (pull q).map
          ((smallEtaleDerivedTensorSheafHomAdjunction B S hS Y A).counit.app C)) := by
    simp only [smallEtaleDerivedPullbackSheafHomMap_eq_homEquiv_counit,
      smallEtaleDerivedPullbackTensorRightIso, NatIso.ofComponents_inv_app, Iso.app_inv,
      Functor.id_obj]
  exact (Stacks.CategoryTheory.BaseChange.map_comp_adjunction _ _ _ _ _ _ _ _).trans
    (congrArg (fun t ↦ affineBaseDerivedSectionsBaseChangeMap B S hS g f f' q w _ ≫
      (representedAffineDerivedSections B S hS U').map
        ((derivedModulePushforward B S hS f').map t)) (h₁.trans h₂.symm))

private theorem trans_square {𝒞 : Type*} [Category* 𝒞] {X X' X'' : 𝒞} {a : X ⟶ X} {b : X' ⟶ X'}
    {c : X'' ⟶ X''} (e : X ≅ X') (e' : X' ≅ X'') (h : a ≫ e.hom = e.hom ≫ b)
    (h' : b ≫ e'.hom = e'.hom ≫ c) : a ≫ (e ≪≫ e').hom = (e ≪≫ e').hom ≫ c := by
  rw [Iso.trans_hom, reassoc_of% h, h', Category.assoc]

private theorem map_square {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {X X' : 𝒞}
    {a : X ⟶ X} {b : X' ⟶ X'} {k : X ⟶ X'} (h : a ≫ k = k ≫ b) :
    F.map a ≫ F.map k = F.map k ≫ F.map b := by
  rw [← F.map_comp, h, F.map_comp]

/-- For a commutative square over `Spec R' ⟶ Spec R`, the derived pullback `Lq^*` sends
multiplication by `r ∈ R` on `C ∈ D(Y)` to multiplication by the image of `r` in `R'` on
`Lq^*C`. -/
theorem pull_map_mulNatTrans_app_of_comp_eq (w : q ≫ f = f' ≫ representedSpaceMap B S hS g)
    (C : D B S hS Y) (r : Γ((toScheme B S hS).obj U, ⊤)) :
    (pull q).map ((mulNatTrans f r).app C) =
      (mulNatTrans f' ((representedAffineCommRingCatHom B S hS g).hom r)).app ((pull q).obj C) := by
  let I := 𝟙_ (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)))
  let σ := affineBaseDerivedSectionsSquareIso B S hS g f f' q w
  let k := ((pullTensor q).app ((pullAffine f).obj I)).app C
  let c := ((tensor Y').mapIso (σ.app I).symm).app ((pull q).obj C)
  have h₁ := congrArg (fun τ ↦ NatTrans.app τ C)
    ((pullTensor q).hom.naturality ((pullAffine f).map (r • 𝟙 I)))
  have h₂ := congrArg (fun τ ↦ NatTrans.app τ ((pull q).obj C))
    (map_square (tensor Y') (σ.inv.naturality (r • 𝟙 I)))
  have h₃ := congrArg (fun a ↦ (k ≪≫ c).hom ≫ ((tensor Y').map ((pullAffine f').map a)).app _)
    (Affine.derivedExtendScalars_map_smul_id g r I)
  exact pull_map_mulNatTrans_app_of_iso f f' q C (k ≪≫ c) ((trans_square k c h₁ h₂).trans h₃)

/-- The canonical map `RHom_Y(A, C) ⊗^L_R R' ⟶ RHom_{Y'}(Lq^*A, Lq^*C)` is an isomorphism:
AxiomMath's `isIso_globalDerivedHomBaseChangeMap_of_isPseudoCoherent` (Stacks 0E4S), since `A` is
pseudo-coherent (Stacks 08IK) and `Y` and `Spec R'` are Tor independent over `Spec R`
(Stacks 08IP). -/
private theorem isIso_globalDerivedHomBaseChangeMap (hY : IsNoetherianSpace Y)
    (hρ : (representedAffineCommRingCatHom B S hS g).hom.Flat)
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    IsIso (globalDerivedHomBaseChangeMap B S hS g f f' q sq.w A C) := by
  have hqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal (Affine.space U).1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj U) B.contains_terminal
      ⟨U, inferInstance, ⟨Functor.RepresentableBy.yoneda U⟩⟩
  have hflat : IsFlat B S hS (representedSpaceMap B S hS g).hom :=
    isFlat_yoneda_map B S hS g (HasRingHomProperty.iff_of_isAffine (P := @Flat) |>.2 hρ)
  exact isIso_globalDerivedHomBaseChangeMap_of_isPseudoCoherent B S hS g f f' q sq
    (isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal (Affine.space U).2 hqs
      hY.1 f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2 hY.2.1
      f.hom)
    (Mates.torIndependent_of_isFlat_or_isFlat _ _ (.inr hflat))
    (hasFiniteTorDimensionRingHom_of_flat _ hρ) A C
    (isPseudoCoherent_of_dminusCoh hY hA) ⟨hC', hC⟩

/-- **Lemma 2.15** (`lem:limits-flat`): let `f : Y ⟶ Spec R` be a morphism from a Noetherian
algebraic space, `R → R'` a flat ring homomorphism and `q : Y' ⟶ Y` the projection from the fibre
product with `Spec R'`.  For `A ∈ D^-_coh(Y)` and a bounded below object `C` of `D_qc(Y)`, the rule
`r ⊗ φ ↦ r • Lq^*φ` is an isomorphism `R' ⊗_R Hom(A, C) ≅ Hom(Lq^*A, Lq^*C)` of `R'`-modules.

Source statement: Let $R$ be a Noetherian ring and $f\colon Y \to \operatorname{Spec}(R)$ a
morphism from a Noetherian algebraic space. [...] Pick $B \in D^-_{\operatorname{coh}}(Y)$ and a
bounded below object $D$ of $D_{\operatorname{qc}}(Y)$. Let $R \to R^\prime$ be a flat ring
homomorphism and
$q\colon Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(R^\prime) \to Y$ the projection. Then
the map $\operatorname{Hom}_{D(Y)}(B,D) \otimes_R R^\prime \to
\operatorname{Hom}(\mathbf{L}q^\ast B, \mathbf{L}q^\ast D)$, given by the rule
$\varphi \otimes r \mapsto r \cdot \mathbf{L}q^\ast\varphi$, is an isomorphism of
$R^\prime$-modules.

The ring `R` need not be Noetherian here, and the two factors of the tensor product are written in
the other order. -/
@[paper Lan26m "lem:limits-flat"]
theorem exists_linearEquiv_tensor_hom_pull (hY : IsNoetherianSpace Y)
    (hρ : (representedAffineCommRingCatHom B S hS g).hom.Flat)
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
    letI := linear f
    letI := linear f'
    ∃ e : Γ((toScheme B S hS).obj U', ⊤) ⊗[Γ((toScheme B S hS).obj U, ⊤)] (A ⟶ C)
        ≃ₗ[Γ((toScheme B S hS).obj U', ⊤)] ((pull q).obj A ⟶ (pull q).obj C),
      ∀ r φ, e (r ⊗ₜ φ) = r • (pull q).map φ := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  let := linear f
  let := linear f'
  have : Module.Flat Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U', ⊤) := hρ
  have : ((representedAffineDerivedAssociated B S hS U ⋙ pull f) ⋙
      (smallEtaleDerivedTensor B S hS Y).flip.obj A).Additive :=
    inferInstanceAs (pullAffineTensor f A).Additive
  have : ((representedAffineDerivedAssociated B S hS U' ⋙ pull f') ⋙
      (smallEtaleDerivedTensor B S hS Y').flip.obj ((pull q).obj A)).Additive :=
    inferInstanceAs (pullAffineTensor f' ((pull q).obj A)).Additive
  have hβ := isIso_globalDerivedHomBaseChangeMap g f f' q hY hρ sq hA hC hC'
  rw [← map_squareIso] at hβ
  refine Stacks.CategoryTheory.BaseChange.exists_linearEquiv_tensor_hom _ _
    (squareIso g f f' q sq.w A)
    (CochainComplex.DerivedExtensionScalars.exists_linearEquiv_tensor_hom_unit _ _ _) hβ
    ((pullAffineTensor f A).mapIso (unitIso _).symm ≪≫ (tensorPullAffineUnitIso f).app A) ?_ ?_
  · exact fun r ↦ (tensor_map_pullAffine_smul_id_comp f _ _ r).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · exact fun r ↦ (tensor_map_pullAffine_smul_id_comp f' _ _ r).trans
      (congrArg (_ ≫ ·) (Category.comp_id _).symm)

end FourierMukai.DirectImageLocalization
