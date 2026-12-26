/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.PullComp
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePushforwardAssoc
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.CompositionUnitConjugate

/-!
# The canonical isomorphism `R(f ≫ g)_* ≅ Rg_* Rf_*`

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of algebraic spaces, `R(f ≫ g)_*` is a right derived
functor of the direct image of complexes of modules, so the units `f_* ⟶ Rf_*`, `g_* ⟶ Rg_*` and
`(f ≫ g)_* ≅ g_* f_*` induce a map `R(f ≫ g)_* ⟶ Rg_* Rf_*` (Stacks 0D6E).  This file proves that it
is an isomorphism, conjugate to the canonical isomorphism `L(f ≫ g)^* ≅ Lf^* Lg^*` of Stacks 0D6D,
and that it is associative.

## Main definitions

* `FourierMukai.BaseChange.pushUnit`: the unit `f_* ⟶ Rf_*` on the homotopy category of
  complexes of modules.
* `FourierMukai.BaseChange.canonicalPushComp`: the canonical isomorphism, called `c_{f,g}` in
  [GL26, Lemma 2.13].

## Main results

* `FourierMukai.BaseChange.conjugateEquiv_pullComp_hom`: `c_{f,g}` is conjugate to `d_{f,g}`.
* `FourierMukai.BaseChange.canonicalPushComp_assoc`: `c_{f,g}` is associative.

## Implementation notes

A map out of `Rf_*` is determined by its composite with `f_* ⟶ Rf_*` (`push_hom_ext`).
Associativity thus reduces to that of the isomorphisms `(f ≫ g)_* ≅ g_* f_*` of direct images of
modules (`AlgebraicGeometry.Space.pushforwardModulesCompAt_assoc`), and conjugacy to
`Stacks.Cohomology.DerivedPushforwardCompositionOfToposHom.compUnit_comp_conjugateEquiv_app`, both
in AxiomMath.

## References

* [GL26] Lemma 2.13
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
open Stacks.Cohomology.DerivedPushforward Stacks.Cohomology.DerivedPullbackOfToposHom
open Stacks.Cohomology.DerivedPushforwardCompositionOfToposHom

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

section Abstract

variable {KW KX KY KZ DW DX DY DZ : Type*}
  [Category* KW] [Category* KX] [Category* KY] [Category* KZ]
  [Category* DW] [Category* DX] [Category* DY] [Category* DZ]
  {QW : KW ⥤ DW} {QX : KX ⥤ DX} {QY : KY ⥤ DY} {QZ : KZ ⥤ DZ}
  {pa : KW ⥤ KX} {pb : KX ⥤ KY} {pc : KY ⥤ KZ}
  {pab : KW ⥤ KY} {pbc : KX ⥤ KZ} {pabc pabc' : KW ⥤ KZ}
  {Ra : DW ⥤ DX} {Rb : DX ⥤ DY} {Rc : DY ⥤ DZ}
  {Rab : DW ⥤ DY} {Rbc : DX ⥤ DZ} {Rabc Rabc' : DW ⥤ DZ}
  {ηa : pa ⋙ QX ⟶ QW ⋙ Ra} {ηb : pb ⋙ QY ⟶ QX ⋙ Rb} {ηc : pc ⋙ QZ ⟶ QY ⋙ Rc}
  {ηab : pab ⋙ QY ⟶ QW ⋙ Rab} {ηbc : pbc ⋙ QZ ⟶ QX ⋙ Rbc} {ηabc : pabc ⋙ QZ ⟶ QW ⋙ Rabc}
  {ηabc' : pabc' ⋙ QZ ⟶ QW ⋙ Rabc'}

/-- Let `c` be comparison maps `Rab ⟶ Ra ⋙ Rb`, … of functors with units `η`, induced by maps
`pab ⟶ pa ⋙ pb`, … of the underlying functors.  If the latter are associative, then the former are
associative after the unit. -/
theorem unit_comp_assoc
    (hab : pab ⟶ pa ⋙ pb) (hbc : pbc ⟶ pb ⋙ pc) (habc : pabc ⟶ pab ⋙ pc) (habc' : pabc' ⟶ pa ⋙ pbc)
    (e : pabc ⟶ pabc') (cab : Rab ⟶ Ra ⋙ Rb) (cbc : Rbc ⟶ Rb ⋙ Rc) (cabc : Rabc ⟶ Rab ⋙ Rc)
    (cabc' : Rabc' ⟶ Ra ⋙ Rbc) (E : Rabc ⟶ Rabc')
    (H : ∀ K, habc.app K ≫ pc.map (hab.app K) = e.app K ≫ habc'.app K ≫ hbc.app (pa.obj K))
    (h₁ : ∀ K, ηab.app K ≫ cab.app (QW.obj K) =
      QY.map (hab.app K) ≫ ηb.app (pa.obj K) ≫ Rb.map (ηa.app K))
    (h₂ : ∀ K, ηbc.app K ≫ cbc.app (QX.obj K) =
      QZ.map (hbc.app K) ≫ ηc.app (pb.obj K) ≫ Rc.map (ηb.app K))
    (h₃ : ∀ K, ηabc.app K ≫ cabc.app (QW.obj K) =
      QZ.map (habc.app K) ≫ ηc.app (pab.obj K) ≫ Rc.map (ηab.app K))
    (h₄ : ∀ K, ηabc'.app K ≫ cabc'.app (QW.obj K) =
      QZ.map (habc'.app K) ≫ ηbc.app (pa.obj K) ≫ Rbc.map (ηa.app K))
    (hE : ∀ K, ηabc.app K ≫ E.app (QW.obj K) = QZ.map (e.app K) ≫ ηabc'.app K) (K : KW) :
    ηabc.app K ≫ cabc.app (QW.obj K) ≫ Rc.map (cab.app (QW.obj K)) =
      ηabc.app K ≫ E.app (QW.obj K) ≫ cabc'.app (QW.obj K) ≫ cbc.app (Ra.obj (QW.obj K)) := by
  have n₁ := ηc.naturality (hab.app K)
  have n₂ := cbc.naturality (ηa.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  rw [reassoc_of% h₃ K, ← Rc.map_comp, h₁, reassoc_of% hE K, reassoc_of% h₄ K, n₂,
    reassoc_of% h₂ (pa.obj K), Rc.map_comp, Rc.map_comp, ← reassoc_of% n₁, ← QZ.map_comp_assoc, H]
  simp

/-- A right inverse of an isomorphism is a left inverse. -/
theorem comp_eq_id_of_isIso {C : Type*} [Category* C] {a b : C} {f : a ⟶ b} {i : b ⟶ a} [IsIso i]
    (h : f ≫ i = 𝟙 a) : i ≫ f = 𝟙 b := by
  rw [← cancel_mono i, Category.assoc, h, Category.comp_id, Category.id_comp]

end Abstract

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y Z : AlgebraicSpaces B S hS}

/-- The homotopy category `K(𝒪_X)` of complexes of `𝒪_X`-modules.  An abbreviation, so that the
instances of `HomotopyCategory` are found. -/
abbrev HtpyMod (X : AlgebraicSpaces B S hS) :=
  HomotopyCategory (smallEtaleRingedTopos B S hS X).Modules (ComplexShape.up ℤ)

/-- The direct image `f_* : K(𝒪_X) ⥤ K(𝒪_Y)`.  An abbreviation, so that the lemmas of AxiomMath
apply. -/
abbrev pushHtpy (f : X ⟶ Y) : HtpyMod X ⥤ HtpyMod Y :=
  pushforwardMapHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The unit `f_* ⟶ Rf_*` (Stacks 07A5).  An abbreviation, so that the lemmas of AxiomMath apply. -/
abbrev pushUnit (f : X ⟶ Y) : pushHtpy f ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ push f :=
  derivedPushforwardUnit (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- `g_* f_* ≅ (f ≫ g)_*` on complexes of modules. -/
def pushHtpyComp (f : X ⟶ Y) (g : Y ⟶ Z) : pushHtpy f ⋙ pushHtpy g ≅ pushHtpy (f ≫ g) :=
  Functor.mapHomotopyCategoryCompIso (pushforwardModulesCompAt B S hS f g) (ComplexShape.up ℤ)

/-- The map `(f ≫ g)_* ≅ g_* f_* ⟶ Rg_* f_* ⟶ Rg_* Rf_*`. -/
def pushCompUnit (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushHtpy (f ≫ g) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ push f ⋙ push g :=
  whiskerRight (pushHtpyComp f g).inv DerivedCategory.Qh ≫
    whiskerLeft (pushHtpy f) (pushUnit g) ≫ whiskerRight (pushUnit f) (push g)

/-- The components of `pushCompUnit`. -/
theorem pushCompUnit_app (f : X ⟶ Y) (g : Y ⟶ Z) (K : HtpyMod X) :
    (pushCompUnit f g).app K = DerivedCategory.Qh.map ((pushHtpyComp f g).inv.app K) ≫
      (pushUnit g).app ((pushHtpy f).obj K) ≫ (push g).map ((pushUnit f).app K) :=
  rfl

/-- `pushCompUnit`, followed by the conjugate of `L(f ≫ g)^* ≅ Lf^* Lg^*`, is the unit of
`R(f ≫ g)_*`. -/
theorem pushCompUnit_comp_conjugateEquiv (f : X ⟶ Y) (g : Y ⟶ Z) (K : HtpyMod X) :
    (pushCompUnit f g).app K ≫
      (conjugateEquiv ((pullPushAdj g).comp (pullPushAdj f)) (pullPushAdj (f ≫ g))
        (pullComp B S hS f g).hom).app (DerivedCategory.Qh.obj K) = (pushUnit (f ≫ g)).app K := by
  have h := compUnit_comp_conjugateEquiv_app
      (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (Z := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS (f ≫ g))
      (pushforwardModulesCompTransport B S hS f g) (pullbackModulesCompTransport B S hS f g)
      rfl K
  have e : (pullComp B S hS f g).hom = (smallEtaleDerivedModulePullbackCompIso B S hS f g).inv := by
    rw [smallEtaleDerivedModulePullbackCompIso_eq_canonical_iso]; rfl
  rw [e]
  exact h

/-- The isomorphisms `g_* f_* ≅ (f ≫ g)_*` of direct images of complexes of modules are
associative. -/
theorem pushHtpyComp_assoc {W : AlgebraicSpaces B S hS} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (K : HtpyMod W) :
    (pushHtpyComp (a ≫ b) c).inv.app K ≫ (pushHtpy c).map ((pushHtpyComp a b).inv.app K) =
      (eqToHom (congrArg pushHtpy (Category.assoc a b c))).app K ≫
        (pushHtpyComp a (b ≫ c)).inv.app K ≫ (pushHtpyComp b c).inv.app ((pushHtpy a).obj K) := by
  have e : (eqToHom (congrArg pushHtpy (Category.assoc a b c))).app K =
    𝟙 ((pushHtpy ((a ≫ b) ≫ c)).obj K) := rfl
  rw [e, Category.id_comp]
  have h : (pushHtpy c).map ((pushHtpyComp a b).hom.app K) ≫ (pushHtpyComp (a ≫ b) c).hom.app K =
      (pushHtpyComp b c).hom.app ((pushHtpy a).obj K) ≫ (pushHtpyComp a (b ≫ c)).hom.app K := by
    obtain ⟨K⟩ := K
    exact congrArg (HomotopyCategory.quotient _ _).map
      (HomologicalComplex.hom_ext _ _ fun n ↦ pushforwardModulesCompAt_assoc B S hS a b c (K.X n))
  exact congrArg Iso.inv (Iso.ext h :
    (pushHtpy c).mapIso ((pushHtpyComp a b).app K) ≪≫ (pushHtpyComp (a ≫ b) c).app K =
      (pushHtpyComp b c).app ((pushHtpy a).obj K) ≪≫ (pushHtpyComp a (b ≫ c)).app K)

/-- The canonical map `R(f ≫ g)_* ⟶ Rg_* Rf_*` (Stacks 0D6E): the map induced by `pushCompUnit`. -/
def pushCompHom (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) ⟶ push f ⋙ push g :=
  (push (f ≫ g)).rightDerivedDesc (pushUnit (f ≫ g))
    (sourceQuasiIso (smallEtaleRingedTopos B S hS X)) _ (pushCompUnit f g)

/-- The canonical map `R(f ≫ g)_* ⟶ Rg_* Rf_*` is characterized by its composite with the unit. -/
theorem pushUnit_comp_pushCompHom (f : X ⟶ Y) (g : Y ⟶ Z) (K : HtpyMod X) :
    (pushUnit (f ≫ g)).app K ≫ (pushCompHom f g).app (DerivedCategory.Qh.obj K) =
      (pushCompUnit f g).app K :=
  (push (f ≫ g)).rightDerived_fac_app (pushUnit (f ≫ g))
    (sourceQuasiIso (smallEtaleRingedTopos B S hS X)) _ (pushCompUnit f g) K

/-- Two maps out of `Rf_*` agree if they agree after the unit `f_* ⟶ Rf_*`. -/
theorem push_hom_ext {f : X ⟶ Y} {G : D B S hS X ⥤ D B S hS Y} {γ₁ γ₂ : push f ⟶ G}
    (h : ∀ K : HtpyMod X, (pushUnit f).app K ≫ γ₁.app (DerivedCategory.Qh.obj K) =
      (pushUnit f).app K ≫ γ₂.app (DerivedCategory.Qh.obj K)) : γ₁ = γ₂ :=
  (push f).rightDerived_ext (pushUnit f) (sourceQuasiIso (smallEtaleRingedTopos B S hS X)) G _ _
    (NatTrans.ext (funext h))

/-- The canonical map, followed by the conjugate of `L(f ≫ g)^* ≅ Lf^* Lg^*`, is the identity. -/
theorem pushCompHom_comp_conjugateEquiv (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushCompHom f g ≫ conjugateEquiv ((pullPushAdj g).comp (pullPushAdj f)) (pullPushAdj (f ≫ g))
        (pullComp B S hS f g).hom = 𝟙 _ := by
  refine push_hom_ext fun K ↦ ?_
  have h := pushCompUnit_comp_conjugateEquiv f g K
  rw [← pushUnit_comp_pushCompHom, Category.assoc] at h
  exact h.trans (Category.comp_id _).symm

/-- **The canonical isomorphism** `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` (Stacks 0D6E).  Its inverse is
conjugate to `d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*`. -/
def canonicalPushComp (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) ≅ push f ⋙ push g where
  hom := pushCompHom f g
  inv := conjugateEquiv ((pullPushAdj g).comp (pullPushAdj f)) (pullPushAdj (f ≫ g))
    (pullComp B S hS f g).hom
  hom_inv_id := pushCompHom_comp_conjugateEquiv f g
  inv_hom_id := by
    have h := pushCompHom_comp_conjugateEquiv f g
    have : IsIso (conjugateEquiv ((pullPushAdj g).comp (pullPushAdj f)) (pullPushAdj (f ≫ g))
      (pullComp B S hS f g).hom) := inferInstance
    exact comp_eq_id_of_isIso h

/-- `c_{f,g}` is characterized by its composite with the unit of `R(f ≫ g)_*`. -/
theorem pushUnit_comp_canonicalPushComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (K : HtpyMod X) :
    (pushUnit (f ≫ g)).app K ≫ (canonicalPushComp f g).hom.app (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map ((pushHtpyComp f g).inv.app K) ≫
        (pushUnit g).app ((pushHtpy f).obj K) ≫ (push g).map ((pushUnit f).app K) :=
  pushUnit_comp_pushCompHom f g K

/-- The unit `f_* ⟶ Rf_*` is compatible with an equality of morphisms. -/
theorem pushUnit_comp_eqToHom {f f' : X ⟶ Y} (h : f = f') (K : HtpyMod X) :
    (pushUnit f).app K ≫ (eqToHom (congrArg (fun k ↦ push k) h)).app (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map ((eqToHom (congrArg pushHtpy h)).app K) ≫ (pushUnit f').app K := by
  subst h
  simp

/-- **`c_{f,g}` and `d_{f,g}` are conjugate** ([GL26, Lemma 2.13]).

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(d and c conjugate)"]
theorem conjugateEquiv_pullComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((pullPushAdj g).comp (pullPushAdj f)) (pullPushAdj (f ≫ g))
      (pullComp B S hS f g).hom = (canonicalPushComp f g).inv :=
  rfl

/-- **`c_{f,g}` is associative** ([GL26, Lemma 2.13]).

The source statement is quoted at `pullPushDataQc`. -/
@[paper GL26 "lem:spacey_Lipman_Hashimoto" "(c associative)"]
theorem canonicalPushComp_assoc {W : AlgebraicSpaces B S hS} (a : W ⟶ X) (b : X ⟶ Y)
    (c : Y ⟶ Z) :
    (canonicalPushComp (a ≫ b) c).hom ≫ whiskerRight (canonicalPushComp a b).hom (push c) ≫
        (Functor.associator (push a) (push b) (push c)).hom =
      eqToHom (congrArg (fun k ↦ push k) (Category.assoc a b c)) ≫
        (canonicalPushComp a (b ≫ c)).hom ≫ whiskerLeft (push a) (canonicalPushComp b c).hom := by
  refine push_hom_ext fun K ↦ ?_
  have key := unit_comp_assoc (ηa := pushUnit a) (ηb := pushUnit b) (ηc := pushUnit c)
    (ηab := pushUnit (a ≫ b)) (ηbc := pushUnit (b ≫ c)) (ηabc := pushUnit ((a ≫ b) ≫ c))
    (ηabc' := pushUnit (a ≫ b ≫ c)) (pushHtpyComp a b).inv (pushHtpyComp b c).inv
    (pushHtpyComp (a ≫ b) c).inv (pushHtpyComp a (b ≫ c)).inv
    (eqToHom (congrArg pushHtpy (Category.assoc a b c))) (canonicalPushComp a b).hom
    (canonicalPushComp b c).hom (canonicalPushComp (a ≫ b) c).hom
    (canonicalPushComp a (b ≫ c)).hom
    (eqToHom (congrArg (fun k ↦ push k) (Category.assoc a b c)))
    (pushHtpyComp_assoc a b c) (pushUnit_comp_canonicalPushComp_hom a b)
    (pushUnit_comp_canonicalPushComp_hom b c) (pushUnit_comp_canonicalPushComp_hom (a ≫ b) c)
    (pushUnit_comp_canonicalPushComp_hom a (b ≫ c))
    (pushUnit_comp_eqToHom (Category.assoc a b c)) K
  simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app,
    Category.comp_id] using key

end FourierMukai.BaseChange
