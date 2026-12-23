/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.KProjectiveCoproducts
import FourierMukai.Scheme.AisleGenBrutal
import FourierMukai.WeakApproximability.AisleClosure
import FourierMukai.WeakApproximability.AisleLiftVanishing
import FourierMukai.WeakApproximability.Functoriality
import FourierMukai.WeakApproximability.GluedAisle
import FourierMukai.WeakApproximability.LiftableClosure
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Complexes in a coproduct and extension closure

Let `C` be an abelian category and `S` a class of objects of its derived category `D(C)`, with
`Coprod S` its closure under isomorphisms, coproducts and extensions
(`RelativeWeakApprox.Coprod`).  A complex lies in `Coprod S` in the following cases:

* it is strictly bounded and its terms, placed in their degrees, lie in `Coprod S`: by induction on
  its length, removing the bottom term with a degreewise split short exact sequence
  (`coprod_Q_obj_of_support`);
* it is a coproduct of K-projective complexes of `Coprod S`, which is a coproduct in `D(C)`
  (`coprod_Q_coproductComplex`);
* it is a complex of projectives in degrees `≤ 0`, its terms, placed in their degrees, lie in
  `Coprod S`, and `Coprod S` is stable under the shift by one: the complex is the colimit of its
  brutal truncations, whose successive maps are degreewise split, so the telescope presents it as a
  cone of coproducts (`coprod_Q_obj_projective_of_isStrictlyLE_zero`).

## Main definitions

* `RelativeWeakApprox.Affine.BoundedAboveFiltration`: a nested system of bounded-above
  complexes mapping to a complex.
* `RelativeWeakApprox.Affine.brutalFiltration`: the brutal truncations of a complex in degrees
  `≤ 0`.

## Main results

* `RelativeWeakApprox.Affine.coprod_Q_obj_of_support`
* `RelativeWeakApprox.Affine.coprod_Q_coproductComplex`
* `RelativeWeakApprox.Affine.coprod_Q_pt_of_telescope`
* `RelativeWeakApprox.Affine.quasiIso_colimitToA_brutal`
* `RelativeWeakApprox.Affine.coprod_Q_obj_projective_of_isStrictlyLE_zero`
-/

@[expose] public section

namespace RelativeWeakApprox.Affine

open RelativeFM RelativeFM.AisleGeneration.Brutal
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w w' v u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Abelian C]

section BoundedAndCoproduct

variable [HasDerivedCategory.{w} C]

/-- A strictly bounded complex belongs to `Coprod S` if all its degree-wise
single complexes do.  The induction removes the bottom term using a brutal,
degree-split short exact sequence. -/
theorem coprod_Q_obj_of_support (S : ObjectProperty (DerivedCategory C))
    (n : ℕ) (K : CochainComplex C ℤ) (a : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE (a + (n : ℤ))]
    (hterm : ∀ i : ℤ, a ≤ i → i ≤ a + (n : ℤ) →
      Coprod S (DerivedCategory.Q.obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) i).obj (K.X i)))) :
    Coprod S (DerivedCategory.Q.obj K) := by
  induction n generalizing K a with
  | zero =>
      let : K.IsStrictlyLE a :=
        (CochainComplex.isStrictlyLE_iff K a).2 (fun i hi =>
          K.isZero_of_isStrictlyLE (a + ((0 : ℕ) : ℤ)) i (by simpa using hi))
      exact (Coprod S).prop_of_iso
        (DerivedCategory.Q.mapIso (isoSingleOfBounds K a)).symm
        (hterm a le_rfl (by simp))
  | succ n ih =>
      let : K.IsStrictlyLE (a + 1 + (n : ℤ)) :=
        (CochainComplex.isStrictlyLE_iff K _).2 (fun i hi =>
          K.isZero_of_isStrictlyLE (a + ((n + 1 : ℕ) : ℤ)) i (by
            push_cast at hi ⊢
            omega))
      have hfirst : Coprod S (DerivedCategory.Q.obj (brutalGE K (a + 1))) := by
        apply ih (brutalGE K (a + 1)) (a + 1)
        intro i hai hib
        have hi : a + 1 ≤ i := hai
        let e := (HomologicalComplex.single C (ComplexShape.up ℤ) i).mapIso
          (brutalGEXIso K (a + 1) i hi)
        exact (Coprod S).prop_of_iso (DerivedCategory.Q.mapIso e).symm
          (hterm i (by omega) (by omega))
      exact Coprod.of_extension
        (DerivedCategory.triangleOfSES (brutalGEShortComplex_shortExact K a))
        (DerivedCategory.triangleOfSES_distinguished (brutalGEShortComplex_shortExact K a))
        hfirst (hterm a le_rfl (by omega))

/-- The explicit degreewise coproduct of K-projective complexes maps to a
coproduct in the derived category, and hence stays in `Coprod S`. -/
theorem coprod_Q_coproductComplex {ι : Type w'} [Small.{w} ι] [HasCoproductsOfShape ι C]
    (S : ObjectProperty (DerivedCategory C)) (K : ι → CochainComplex C ℤ)
    [∀ i, (K i).IsKProjective]
    (hK : ∀ i, Coprod S (DerivedCategory.Q.obj (K i))) :
    Coprod S (DerivedCategory.Q.obj (CochainComplex.coproductCocone K).pt) := by
  let pres : ColimitPresentation (Discrete ι)
      (DerivedCategory.Q.obj (CochainComplex.coproductCocone K).pt) :=
    { diag := Discrete.functor (fun i => DerivedCategory.Q.obj (K i))
      ι := (DerivedCategory.coproductCofan K).ι
      isColimit := DerivedCategory.isColimitCoproductCofan K }
  exact Coprod.of_colimitPresentation (P := S)
    (pres.reindex (Discrete.equivalence (equivShrink.{w} ι)).inverse)
    (fun j => hK ((equivShrink.{w} ι).symm j.as))

end BoundedAndCoproduct

/-- A nested system of bounded-above complexes `B n` (strictly in degrees `≤ n`) mapping
compatibly to a complex `A`. -/
structure BoundedAboveFiltration (A : CochainComplex C ℤ) where
  /-- The `n`-th approximation. -/
  B : ℕ → CochainComplex C ℤ
  /-- The `n`-th approximation is strictly in degrees `≤ n`. -/
  isStrictlyLE (n : ℕ) : (B n).IsStrictlyLE (n : ℤ)
  /-- The transition maps. -/
  step (n : ℕ) : B n ⟶ B (n + 1)
  /-- The maps to `A`. -/
  toA (n : ℕ) : B n ⟶ A
  /-- The maps to `A` are compatible with the transition maps. -/
  step_toA (n : ℕ) : step n ≫ toA (n + 1) = toA n

attribute [instance] BoundedAboveFiltration.isStrictlyLE

/-- The sequential diagram of the approximations of a filtration. -/
noncomputable def filtrationDiagram
    {A : CochainComplex C ℤ} (F : BoundedAboveFiltration A) :
    ℕ ⥤ CochainComplex C ℤ :=
  Functor.ofSequence F.step

/-- A cocone on the approximations with point `A` provided by the filtration. -/
noncomputable def filtrationToACocone {A : CochainComplex C ℤ}
    (F : BoundedAboveFiltration A) : Cocone (filtrationDiagram F) := by
  refine Cocone.mk A ?_
  apply NatTrans.ofSequence F.toA
  intro n
  simp only [filtrationDiagram, Functor.ofSequence_obj,
    Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
  exact (F.step_toA n).trans (Category.comp_id _).symm

/-- The comparison from the colimit of the approximations to `A`. -/
noncomputable def filtrationColimitToA {A : CochainComplex C ℤ}
    (F : BoundedAboveFiltration A) [HasColimitsOfShape ℕ C] :
    colimit (filtrationDiagram F) ⟶ A :=
  (colimit.isColimit (filtrationDiagram F)).desc (filtrationToACocone F)

/-- The nested brutal truncations `brutalGE K (-n)` of a complex bounded above
by zero. -/
noncomputable def brutalFiltration (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] :
    BoundedAboveFiltration K where
  B n := brutalGE K (-(n : ℤ))
  isStrictlyLE n :=
    (CochainComplex.isStrictlyLE_iff _ (n : ℤ)).2 (fun i hi =>
      (brutalGE K (-(n : ℤ))).isZero_of_isStrictlyLE 0 i (by omega))
  step n := brutalGEιOfLE K (by
    push_cast
    omega : -(((n + 1 : ℕ) : ℤ)) ≤ -(n : ℤ))
  toA n := brutalGEι K (-(n : ℤ))
  step_toA n := brutalGEιOfLE_comp_brutalGEι K _

/-- A degreewise retraction of the successor maps in `brutalFiltration`. -/
noncomputable def brutalFiltrationStepRetraction (K : CochainComplex C ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : ℤ) :
    (brutalGE K (-(((n + 1 : ℕ) : ℤ)))).X i ⟶ (brutalGE K (-(n : ℤ))).X i :=
  brutalGEιOfLERetractionHom K (by push_cast; omega : -(((n + 1 : ℕ) : ℤ)) ≤ -(n : ℤ)) i

lemma brutalFiltration_step_retraction (K : CochainComplex C ℤ) [K.IsStrictlyLE 0]
    (n : ℕ) (i : ℤ) :
    ((brutalFiltration K).step n).f i ≫ brutalFiltrationStepRetraction K n i = 𝟙 _ := by
  exact brutalGEιOfLE_retraction_f K _ i

section Derived

variable [HasDerivedCategory.{w} C] [HasCoproductsOfShape ℕ C] [HasColimitsOfShape ℕ C]

omit [HasColimitsOfShape ℕ C] in
/-- The explicit coproduct complex of a sequence of K-projective complexes
maps to a derived coproduct. -/
theorem coprod_Q_telescopeCoproduct (S : ObjectProperty (DerivedCategory C))
    (P : ℕ ⥤ CochainComplex C ℤ) [∀ n, (P.obj n).IsKProjective]
    (hP : ∀ n, Coprod S (DerivedCategory.Q.obj (P.obj n))) :
    Coprod S (DerivedCategory.Q.obj (CochainComplex.Telescope.coproduct P)) := by
  let pres : ColimitPresentation (Discrete ℕ)
      (DerivedCategory.Q.obj
        (CochainComplex.coproductCocone (fun n => P.obj n)).pt) :=
    { diag := Discrete.functor (fun n => DerivedCategory.Q.obj (P.obj n))
      ι := (DerivedCategory.coproductCofan (fun n => P.obj n)).ι
      isColimit := DerivedCategory.isColimitCoproductCofan (fun n => P.obj n) }
  have h : Coprod S (DerivedCategory.Q.obj
      (CochainComplex.coproductCocone (fun n => P.obj n)).pt) :=
    Coprod.of_colimitPresentation (P := S)
      (pres.reindex (Discrete.equivalence Equiv.ulift).functor)
      (fun j => hP j.as.down)
  exact (Coprod S).prop_of_iso
    (DerivedCategory.Q.mapIso (CochainComplex.Telescope.coproductIso P)) h

/-- A sequential colimit with degreewise split successor maps lies in `Coprod S`
if its stages do, provided `Coprod S` is stable under positive shift. -/
theorem coprod_Q_pt_of_telescope (S : ObjectProperty (DerivedCategory C))
    (P : ℕ ⥤ CochainComplex C ℤ) (c : Cocone P) (hc : IsColimit c)
    [∀ n, (P.obj n).IsKProjective]
    (q : ∀ n i, (P.obj (n + 1)).X i ⟶ (P.obj n).X i)
    (hq : ∀ n i, (CategoryTheory.Limits.Telescope.step P n).f i ≫ q n i = 𝟙 _)
    (hP : ∀ n, Coprod S (DerivedCategory.Q.obj (P.obj n)))
    (hshift : ∀ {X : DerivedCategory C}, Coprod S X → Coprod S (X⟦(1 : ℤ)⟧)) :
    Coprod S (DerivedCategory.Q.obj c.pt) := by
  let σ := fun i => CochainComplex.Telescope.splitting P c hc q hq i
  have hS : (CochainComplex.Telescope.shortComplex P c).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i => (σ i).shortExact)
  let T := DerivedCategory.triangleOfSES hS
  have hT : T ∈ distTriang (DerivedCategory C) := DerivedCategory.triangleOfSES_distinguished hS
  have hcop : Coprod S (DerivedCategory.Q.obj (CochainComplex.Telescope.coproduct P)) :=
    coprod_Q_telescopeCoproduct S P hP
  exact Coprod.of_extension T.rotate ((rotate_distinguished_triangle T).1 hT)
    hcop (hshift hcop)

end Derived

section EventuallyConstant

variable [HasColimitsOfShape ℕ C]

/-- The filtration-colimit comparison is an isomorphism in a degree where one
leg is an isomorphism and the evaluated diagram is eventually constant. -/
lemma isIso_filtrationColimitToA_f_of_eventually {A : CochainComplex C ℤ}
    (F : BoundedAboveFiltration A) (N : ℕ) (p : ℤ)
    (h : (filtrationDiagram F ⋙
      HomologicalComplex.eval C (ComplexShape.up ℤ) p).IsEventuallyConstantFrom N)
    [IsIso ((F.toA N).f p)] :
    IsIso ((filtrationColimitToA F).f p) := by
  let E := HomologicalComplex.eval C (ComplexShape.up ℤ) p
  let c := filtrationToACocone F
  let : IsIso ((E.mapCocone c).ι.app N) := by
    simp only [E, c, Functor.mapCocone_ι_app, HomologicalComplex.eval_map,
      filtrationToACocone, NatTrans.ofSequence_app]
    infer_instance
  have hc : IsColimit (E.mapCocone c) := h.isColimitOfIsIso (E.mapCocone c)
  have hdesc : IsIso ((colimit.isColimit (filtrationDiagram F ⋙ E)).desc
      (E.mapCocone c)) :=
    (IsColimit.nonempty_isColimit_iff_isIso_desc
      (colimit.isColimit (filtrationDiagram F ⋙ E))).1 ⟨hc⟩
  have hcomp : IsIso ((preservesColimitIso E (filtrationDiagram F)).inv ≫
      E.map (filtrationColimitToA F)) := by
    rw [show filtrationColimitToA F = colimit.desc (filtrationDiagram F) c from rfl]
    rw [preservesColimitIso_inv_comp_desc]
    exact hdesc
  exact IsIso.of_isIso_comp_left
    (preservesColimitIso E (filtrationDiagram F)).inv
    (E.map (filtrationColimitToA F))

omit [HasColimitsOfShape ℕ C] in
/-- The brutal filtration is degreewise eventually constant from `p.natAbs + 1`. -/
lemma isEventuallyConstantFrom_brutalFiltration_eval (K : CochainComplex C ℤ)
    [K.IsStrictlyLE 0] (p : ℤ) :
    (filtrationDiagram (brutalFiltration K) ⋙
      HomologicalComplex.eval C (ComplexShape.up ℤ) p).IsEventuallyConstantFrom
        (p.natAbs + 1) := by
  intro m f
  have hm : p.natAbs + 1 ≤ m := leOfHom f
  have hN : -(((p.natAbs + 1 : ℕ) : ℤ)) ≤ p := by
    have := Int.le_natAbs (a := p)
    omega
  have hmz : ((p.natAbs + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hp : -((m : ℤ)) ≤ p := by omega
  let : IsIso (((brutalFiltration K).toA (p.natAbs + 1)).f p) :=
    isIso_brutalGEι_f K _ _ hN
  let : IsIso (((brutalFiltration K).toA m).f p) :=
    isIso_brutalGEι_f K _ _ hp
  change IsIso (((filtrationDiagram (brutalFiltration K)).map f).f p)
  refine IsIso.of_isIso_fac_right
    (g := ((filtrationDiagram (brutalFiltration K)).map f).f p)
    (f := ((brutalFiltration K).toA m).f p)
    (h := ((brutalFiltration K).toA (p.natAbs + 1)).f p) ?_
  have h := (filtrationToACocone (brutalFiltration K)).w f
  have h' : (filtrationDiagram (brutalFiltration K)).map f ≫
      (brutalFiltration K).toA m = (brutalFiltration K).toA (p.natAbs + 1) := by
    simpa only [filtrationToACocone, NatTrans.ofSequence_app,
      Functor.const_obj_map, Category.comp_id] using h
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.eval_map,
    Functor.comp_map] using congrArg (fun φ => φ.f p) h'

/-- The colimit of the brutal truncations of a complex in degrees `≤ 0` maps quasi-isomorphically
to it. -/
lemma quasiIso_colimitToA_brutal (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] :
    QuasiIso (filtrationColimitToA (brutalFiltration K)) := by
  let (p : ℤ) : IsIso ((filtrationColimitToA (brutalFiltration K)).f p) := by
    let : IsIso (((brutalFiltration K).toA (p.natAbs + 1)).f p) :=
      isIso_brutalGEι_f K _ _ (by
        have := Int.le_natAbs (a := p)
        omega)
    exact isIso_filtrationColimitToA_f_of_eventually (brutalFiltration K) (p.natAbs + 1) p
      (isEventuallyConstantFrom_brutalFiltration_eval K p)
  let : IsIso (filtrationColimitToA (brutalFiltration K)) :=
    HomologicalComplex.Hom.isIso_of_components _
  infer_instance

end EventuallyConstant

section Projective

variable [HasDerivedCategory.{w} C] [HasCoproductsOfShape ℕ C] [HasColimitsOfShape ℕ C]

/-- A bounded-above complex of projectives is in `Coprod S` as soon as all
its degree-wise singles in nonpositive degrees are, and `Coprod S` is stable
under positive shift. -/
theorem coprod_Q_obj_projective_of_isStrictlyLE_zero
    (S : ObjectProperty (DerivedCategory C)) (K : CochainComplex C ℤ)
    [K.IsStrictlyLE 0] [∀ i, Projective (K.X i)]
    (hterm : ∀ i : ℤ, i ≤ 0 → Coprod S (DerivedCategory.Q.obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) i).obj (K.X i))))
    (hshift : ∀ {X : DerivedCategory C}, Coprod S X → Coprod S (X⟦(1 : ℤ)⟧)) :
    Coprod S (DerivedCategory.Q.obj K) := by
  let F := brutalFiltration K
  let (n : ℕ) : ((filtrationDiagram F).obj n).IsKProjective := by
    let : (brutalGE K (-(n : ℤ))).IsStrictlyLE (n : ℤ) :=
      (CochainComplex.isStrictlyLE_iff _ _).2 (fun i hi =>
        (brutalGE K (-(n : ℤ))).isZero_of_isStrictlyLE 0 i (by omega))
    let (i : ℤ) : Projective ((brutalGE K (-(n : ℤ))).X i) := by
      by_cases hi : -(n : ℤ) ≤ i
      · exact Projective.of_iso (brutalGEXIso K (-(n : ℤ)) i hi).symm inferInstance
      · exact (isZero_brutalGE_X K (by omega)).projective
    change (brutalGE K (-(n : ℤ))).IsKProjective
    exact CochainComplex.isKProjective_of_projective _ (n : ℤ)
  have hstage (n : ℕ) : Coprod S (DerivedCategory.Q.obj ((filtrationDiagram F).obj n)) := by
    let : (brutalGE K (-(n : ℤ))).IsStrictlyLE (-(n : ℤ) + (n : ℤ)) :=
      (CochainComplex.isStrictlyLE_iff _ _).2 (fun i hi =>
        (brutalGE K (-(n : ℤ))).isZero_of_isStrictlyLE 0 i (by omega))
    apply coprod_Q_obj_of_support S n (brutalGE K (-(n : ℤ))) (-(n : ℤ))
    intro i hai hib
    let e := (HomologicalComplex.single C (ComplexShape.up ℤ) i).mapIso
      (brutalGEXIso K (-(n : ℤ)) i hai)
    exact (Coprod S).prop_of_iso (DerivedCategory.Q.mapIso e).symm
      (hterm i (by omega))
  have hcolim : Coprod S (DerivedCategory.Q.obj (colimit (filtrationDiagram F))) := by
    apply coprod_Q_pt_of_telescope S (filtrationDiagram F)
      (colimit.cocone _) (colimit.isColimit _)
      (fun n i => brutalFiltrationStepRetraction K n i) _ hstage hshift
    intro n i
    simpa only [CategoryTheory.Limits.Telescope.step, filtrationDiagram,
      Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_obj] using
        brutalFiltration_step_retraction K n i
  let : QuasiIso (filtrationColimitToA F) := quasiIso_colimitToA_brutal K
  let : IsIso (DerivedCategory.Q.map (filtrationColimitToA F)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  exact (Coprod S).prop_of_iso
    (asIso (DerivedCategory.Q.map (filtrationColimitToA F))) hcolim

end Projective

end

end RelativeWeakApprox.Affine
