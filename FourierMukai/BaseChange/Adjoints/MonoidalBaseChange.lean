/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.BaseChange.Adjoints.MonoidalMate
public import FourierMukai.BaseChange.Cube
public import FourierMukai.Mates.MonoidalPull
public import FourierMukai.Mates.Qcqs
public import
    StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorComp
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
public import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral

/-!
# The base change map `θ_□` is monoidal (Stacks 0H9A, cup products)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): the left boundary of the diagram
`diag:relative_dual_base_change_compatibility` uses that the base change map
`α = θ_□ : Lg^* Rf_* ⟶ Rf'_* L(g')^*` (Stacks 07A7) is compatible with the relative cup products
`Rf_*A ⊗ Rf_*A' ⟶ Rf_*(A ⊗ A')` (Stacks 0B6C, 0H9A).  This is formal once the pseudofunctoriality
of `L(-)^*` is monoidal (GL26 Lemma 2.13, `lem:spacey_Lipman_Hashimoto`, monoidal part).

## Main results

* `isMonoidal_smallEtaleDerivedModulePullbackCompIso_hom`: the compositor
  `d_{f,g} : Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D is a monoidal natural isomorphism, for the
  monoidal structures `pullMonoidal` (Stacks 07A4).
* `isMonoidal_pullComp_hom`, `isMonoidal_pullComp_qc`: hence so are the composition isomorphisms of
  `pullPushData` on `D(𝒪)` (`pullComp_hom_eq`) and of `dqcPullPushData` on `D_qc`.
* `isMonoidal_lam_qc`: hence so is `λ_□` of `dqcPullPushData`.
* `isMonoidal_theta_qc`: hence (doctrinal adjunction, `isMonoidal_mateEquiv`) `θ_□` of
  `dqcPullPushData`, the mate of `λ_□`, is monoidal for the lax monoidal structures of `Rf_*`,
  `Rf'_*` as right adjoints (`Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the relative
  cup product, `pushPairing_eq_μ`).

## Implementation notes

The proofs use AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp` (Stacks
07A4 is compatible with the compositors of 0D6D),
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity` (for `pullMonoidal`) and
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq` (the two spellings of 0D6D
agree), and Stacks 08F4, 08F5, 08FA (for `D_qc`).

## References

* [GL26] Lemma 2.13, Lemma-Definition 7.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 07A7, 08F4, 08F5, 08FA, 0B6C,
  0D6D, 0H9A.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

open FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The composition isomorphism of derived pullback is monoidal** (GL26 Lemma 2.13,
`lem:spacey_Lipman_Hashimoto`, monoidal part: `d_{f,g}` is a monoidal natural isomorphism): for
`f : X ⟶ Y`, `g : Y ⟶ Z`, the compositor `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D
(`smallEtaleDerivedModulePullbackCompIso`) is a monoidal natural transformation for the monoidal
structures `pullMonoidal` (Stacks 07A4).  The compatibility with `δ` is
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp`; the one with the units follows
(`isMonoidal_of_δ`). -/
theorem isMonoidal_smallEtaleDerivedModulePullbackCompIso_hom
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalD X; letI := monoidalD Y; letI := monoidalD Z
    letI := pullMonoidal f; letI := pullMonoidal g
    letI := pullMonoidal (f ≫ g)
    NatTrans.IsMonoidal (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom := by
  let := monoidalD X; let := monoidalD Y; let := monoidalD Z
  let := pullMonoidal f; let := pullMonoidal g
  let := pullMonoidal (f ≫ g)
  refine isMonoidal_of_δ _ fun A A' ↦ ?_
  have h := NatTrans.congr_app (AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp f g)
    (A, A')
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at h
  rw [OplaxMonoidal.comp_δ, pullMonoidal_δ, pullMonoidal_δ, pullMonoidal_δ, Category.assoc]
  exact h

/-- The composition isomorphism `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of `pullPushData` (AxiomMath's canonical
0D6D datum) is the inverse of the compositor `smallEtaleDerivedModulePullbackCompIso` (the two
spellings of 0D6D agree, `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`). -/
theorem pullComp_hom_eq {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullComp B S hS f g).hom = (smallEtaleDerivedModulePullbackCompIso B S hS f g).inv := by
  rw [pullComp, Iso.symm_hom, canonical_iso_eq_compIso,
    ← smallEtaleDerivedModulePullbackCompIso_eq]
  simp

/-- **GL26 Lemma 2.13, monoidal (`d_{f,g}`), on `D(𝒪)`**: the composition isomorphism
`L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of `pullPushData` is monoidal
(`isMonoidal_smallEtaleDerivedModulePullbackCompIso_hom`). -/
theorem isMonoidal_pullComp_hom {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalD X; letI := monoidalD Y; letI := monoidalD Z
    letI := pullMonoidal f; letI := pullMonoidal g
    letI := pullMonoidal (f ≫ g)
    NatTrans.IsMonoidal (pullComp B S hS f g).hom := by
  let := monoidalD X; let := monoidalD Y; let := monoidalD Z
  let := pullMonoidal f; let := pullMonoidal g
  let := pullMonoidal (f ≫ g)
  have := isMonoidal_smallEtaleDerivedModulePullbackCompIso_hom f g
  rw [pullComp_hom_eq]
  infer_instance

/-- **GL26 Lemma 2.13, monoidal (`d_{f,g}`), on `D_qc`**: the composition isomorphism
`L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of `dqcPullPushData` is monoidal for the monoidal structures
`pullQcMonoidal`.  Componentwise `isMonoidal_pullComp_hom`. -/
theorem isMonoidal_pullComp_qc {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalDqc X.obj; letI := monoidalDqc Y.obj
    letI := monoidalDqc Z.obj
    letI := pullQcMonoidal f.hom
    letI := pullQcMonoidal g.hom
    letI := pullQcMonoidal (f ≫ g).hom
    NatTrans.IsMonoidal (F₁ := pullQc (f ≫ g).hom)
      (F₂ := pullQc g.hom ⋙ pullQc f.hom)
      (dqcPullPushData.pullComp f g).hom := by
  let := monoidalDqc X.obj; let := monoidalDqc Y.obj
  let := monoidalDqc Z.obj
  let := pullQcMonoidal f.hom
  let := pullQcMonoidal g.hom
  let := pullQcMonoidal (f ≫ g).hom
  have : IsIso (C := (Dqc X.obj).FullSubcategory)
      ((dqcPullPushData.pullComp f g).hom.app (𝟙_ (Dqc Z.obj).FullSubcategory)) :=
    Iso.isIso_hom ((dqcPullPushData.pullComp f g).app _)
  refine @isMonoidal_of_δ _ _ _ _ _ _ (pullQc (f ≫ g).hom)
    (pullQc g.hom ⋙ pullQc f.hom) _ _ _ this fun A A' ↦ ?_
  let := monoidalD X.obj; let := monoidalD Y.obj; let := monoidalD Z.obj
  let := pullMonoidal f.hom; let := pullMonoidal g.hom
  let := pullMonoidal (f.hom ≫ g.hom)
  have := isMonoidal_pullComp_hom f.hom g.hom
  have hD := NatTrans.IsMonoidal.app_tensor_comp_δ (pullComp B S hS f.hom g.hom).hom
    A.obj A'.obj
  apply ObjectProperty.hom_ext
  exact hD

/-- The identification `Lk₁^* = Lk₂^*` of `D_qc` along an equality `k₁ = k₂` is monoidal. -/
theorem isMonoidal_eqToHom_pullQc {X Y : AlgebraicSpaces B S hS} {k₁ k₂ : X ⟶ Y} (h : k₁ = k₂) :
    letI := monoidalDqc X; letI := monoidalDqc Y
    letI := pullQcMonoidal k₁; letI := pullQcMonoidal k₂
    NatTrans.IsMonoidal (eqToHom (congrArg (fun k ↦ pullQc k) h)) := by
  subst h
  let := monoidalDqc X; let := monoidalDqc Y
  let := pullQcMonoidal k₁
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (pullQc k₁)))

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **`λ_□` of `D_qc` is monoidal**: for a commutative square of quasi-compact quasi-separated
spaces, the pseudofunctoriality isomorphism `λ_□ : Lq^* ⋙ L(p')^* ≅ Lp^* ⋙ L(q')^*` of
`dqcPullPushData` (composition isomorphisms of Stacks 0D6D) is a monoidal natural transformation for
the monoidal structures `pullQcMonoidal` (`isMonoidal_pullComp_qc`). -/
theorem isMonoidal_lam_qc (sq : CommSq p' q' q p) :
    letI := monoidalDqc X.obj; letI := monoidalDqc Z.obj
    letI := monoidalDqc X'.obj; letI := monoidalDqc Z'.obj
    letI := pullQcMonoidal p.hom; letI := pullQcMonoidal q.hom
    letI := pullQcMonoidal p'.hom
    letI := pullQcMonoidal q'.hom
    NatTrans.IsMonoidal (F₁ := pullQc q.hom ⋙ pullQc p'.hom)
      (F₂ := pullQc p.hom ⋙ pullQc q'.hom)
      (dqcPullPushData.lam sq).hom := by
  let := monoidalDqc X.obj; let := monoidalDqc Z.obj
  let := monoidalDqc X'.obj; let := monoidalDqc Z'.obj
  let := pullQcMonoidal p.hom; let := pullQcMonoidal q.hom
  let := pullQcMonoidal p'.hom; let := pullQcMonoidal q'.hom
  let := pullQcMonoidal (p' ≫ q).hom
  let := pullQcMonoidal (q' ≫ p).hom
  let c₁ : pullQc (p' ≫ q).hom ≅ pullQc q.hom ⋙ pullQc p'.hom :=
    dqcPullPushData.pullComp p' q
  let c₂ : pullQc (q' ≫ p).hom ≅ pullQc p.hom ⋙ pullQc q'.hom :=
    dqcPullPushData.pullComp q' p
  have : NatTrans.IsMonoidal c₁.hom := isMonoidal_pullComp_qc p' q
  have : NatTrans.IsMonoidal c₂.hom := isMonoidal_pullComp_qc q' p
  have := isMonoidal_eqToHom_pullQc (congrArg (fun k ↦ k.hom) sq.w)
  have hlam : (dqcPullPushData.lam sq).hom =
      c₁.inv ≫ eqToHom (congrArg (fun k ↦ pullQc k) (congrArg (fun k ↦ k.hom) sq.w)) ≫
        c₂.hom := rfl
  rw [hlam]
  infer_instance

/-- **The base change map `θ_□` of `D_qc` is monoidal** (Stacks 0H9A, the cup product part): for a
commutative square of quasi-compact quasi-separated spaces, `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of
`dqcPullPushData` (GL26 Lemma-Definition 7.13) is a monoidal natural transformation for the monoidal
structures `pullQcMonoidal` of the pullbacks and the lax monoidal structures
`Adjunction.rightAdjointLaxMonoidal` of `Rp_*`, `Rp'_*` (the relative cup products,
`pushPairing_eq_μ`).  Doctrinal adjunction (`isMonoidal_mateEquiv`) for `θ_□ = mate(λ_□)`, with
`λ_□` monoidal (`isMonoidal_lam_qc`).  (Comparing the components of `θ_□` on `D_qc` with those on
`D(𝒪)` instead makes the kernel unfold `PullPushData.theta`; see `Mates.isIso_theta_of_forall_app`.)
-/
theorem isMonoidal_theta_qc (sq : CommSq p' q' q p) :
    letI := monoidalDqc X.obj; letI := monoidalDqc Z.obj
    letI := monoidalDqc X'.obj; letI := monoidalDqc Z'.obj
    letI := pullQcMonoidal p.hom; letI := pullQcMonoidal q.hom
    letI := pullQcMonoidal p'.hom
    letI := pullQcMonoidal q'.hom
    letI := @Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ (pullQc p.hom)
      (pushQc p.hom (isQcqsHom p).qc (isQcqsHom p).qs) (dqcPullPushData.adj
          p) _
    letI := @Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ (pullQc p'.hom)
      (pushQc p'.hom (isQcqsHom p').qc (isQcqsHom p').qs)
      (dqcPullPushData.adj p') _
    NatTrans.IsMonoidal
      (F₁ := pushQc p.hom (isQcqsHom p).qc (isQcqsHom p).qs ⋙ pullQc q.hom)
      (F₂ := pullQc q'.hom ⋙ pushQc p'.hom (isQcqsHom p').qc (isQcqsHom p').qs)
      (dqcPullPushData.theta sq) := by
  let := monoidalDqc X.obj; let := monoidalDqc Z.obj
  let := monoidalDqc X'.obj; let := monoidalDqc Z'.obj
  let := pullQcMonoidal p.hom; let := pullQcMonoidal q.hom
  let := pullQcMonoidal p'.hom; let := pullQcMonoidal q'.hom
  have := isMonoidal_lam_qc sq
  exact isMonoidal_mateEquiv (G := pullQc q.hom) (H := pullQc q'.hom)
    (L₁ := pullQc p.hom) (L₂ := pullQc p'.hom) (dqcPullPushData.adj p)
    (dqcPullPushData.adj p') (dqcPullPushData.lam sq).hom

end FourierMukai.BaseChange
