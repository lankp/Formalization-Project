/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.Defs

/-!
# Characterizing lemmas for `f^×`, `f^!` and their maps

Lemmas on the definitions of `FourierMukai/Duality/Defs.lean`: the values of `f^!`, of the base
change map of `f^×`, of `χ` and of `σ`, and criteria for the base change map of `f^!`, for `σ` and
for `ρ` to be isomorphisms.  Other files use them, and not the bodies of the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Functors

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- `f^!` is the composite of `p^×` and `Lj^*`. -/
theorem upperShriek_eq {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hp : IsQcqsHom c.p) : upperShriek c hXqc hXqs = upperTimes c.p hp ⋙ pullQc c.j :=
  rfl

end Functors

end FourierMukai.Duality

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- The base change map is AxiomMath's `quasicoherentDerivedRightAdjointBaseChangeMap`. -/
theorem upperTimesBaseChange_eq (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hv : IsFlat B S hS v.hom) :
    upperTimesBaseChange sq hg hYqc hYqs hv =
      quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hg.srcQc hg.srcQs
        hg.tgtQs hYqc hYqs (torIndependent_of_isFlat_left v g hv).symm :=
  rfl

end Square

section BaseChangeOfCompactification

variable {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {v : X' ⟶ X} {u : Y' ⟶ Y}
  {f' : Y' ⟶ X'} (sq : IsPullback u f' f v) (c : Compactification f)

/-- A functor `F` inverts the base change morphism `Lu^* f^! E ⟶ f'^! Lv^* E` once it inverts the
pullback, along the open immersion of the base change of `c`, of the base change map of the proper
part of `c`. -/
theorem isIso_map_shriekBaseChange_app (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hX'N : IsNoetherian B S hS B.contains_terminal X'.1) (hvf : IsFlat B S hS v.hom)
    (hp : IsQcqsHom c.p) {C : Type*} [Category* C]
    (F : (AlgebraicSpace.Dqc Y').FullSubcategory ⥤ C) (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (h : IsIso (F.map ((pullQc (compactificationBaseChangeJ sq c)).map ((upperTimesBaseChange
      (IsPullback.of_hasPullback c.p v) hp hX'N.1 hX'N.2.1 hvf).app E)))) :
    IsIso (F.map ((shriekBaseChange sq c hXN hX'N hvf).app E)) := by
  simp only [shriekBaseChange]
  exact (congrArg IsIso (F.map_comp _ _)).mpr (IsIso.comp_isIso'
    (@Functor.map_isIso _ _ _ _ _ _ F _
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)) h)

end BaseChangeOfCompactification

section Tensor

/-- `χ(f,E,G)` is AxiomMath's map of Stacks 0E5P for its right adjoint
`quasicoherentDerivedRightAdjoint` (the two right adjoints of `Rf_*` coincide by definition). -/
theorem chi_eq {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f)
    (E G : (AlgebraicSpace.Dqc Y).FullSubcategory) :
    chi f hf E G =
      quasicoherentDerivedCompareWithPullbackTensor B.contains_terminal f hf.srcQc hf.srcQs hf.tgtQs
        E G :=
  rfl

/-- The components of `chiNat f hf` are the maps `χ(f,E,G)`. -/
theorem chiNat_app {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f)
    (K : (AlgebraicSpace.Dqc Y).FullSubcategory × (AlgebraicSpace.Dqc Y).FullSubcategory) :
    (chiNat f hf).app K = chi f hf K.1 K.2 :=
  rfl

/-- `σ(f,E,G)` is the component of `sigmaNat` at `(E, G)`. -/
theorem sigma_eq {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory) :
    sigma c hXqc hXqs E G = (sigmaNat c hXqc hXqs).app (E, G) :=
  rfl

/-- `σ(f, E, G)` is an isomorphism if `χ(p, E, G)` is one, for `p` the proper part of the
compactification of `f`. -/
theorem isIso_sigma_of_isIso_chi {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) (hp : IsQcqsHom c.p)
    (E G : (AlgebraicSpace.Dqc X).FullSubcategory) (h : IsIso (chi c.p hp E G)) :
    IsIso (sigma c hXqc hXqs E G) := by
  change IsIso (_ ≫ _ ≫ (pullQc c.j).map (chi c.p hp E G))
  exact IsIso.comp_isIso' (NatIso.hom_app_isIso _ _)
    (IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) (Functor.map_isIso _ _))

end Tensor

/-- `ρ_E` is an isomorphism once `Lj₁^* Li^*` of the base change map of `(u', p', p₃, j₂)` at
`p₂^× E` is one: the other constituents of `ρ` are isomorphisms. -/
theorem isIso_rhoOfIso_app {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X}
    (D : RhoData f g) (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hi : IsQcqsHom D.i)
    (e : upperTimes D.i hi ≅ pullQc D.i) (hp₂ : IsQcqsHom D.c₂.p) (hp₃ : IsQcqsHom D.c₃.p)
    (hj₂ : IsFlat B S hS D.c₂.j.hom) (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (h : IsIso ((pullQc D.c₁.j).map ((pullQc D.i).map
      ((upperTimesBaseChange (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1 hYN.2.1 hj₂).app
        ((upperTimes D.c₂.p hp₂).obj E))))) :
    IsIso ((rhoOfIso D hXN hYN hi e).app E) := by
  simp only [rhoOfIso]
  exact IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)
    (IsIso.comp_isIso' h (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) E)))

end FourierMukai.Duality
