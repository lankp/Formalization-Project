/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/IntegralComplexIsAResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplex
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Preliminaries.Tags.StacksAttribute

/-!
# The integral Čech complex is a resolution

The homology of the integral Čech complex of a family `{U_i ⟶ X}` vanishes in positive degrees. Its
value at `V` is the complex of the free abelian groups on the tuples `(g_0, …, g_p)` of morphisms
`g_k : V ⟶ U_{i_k}` with the same composite `φ : V ⟶ X`. If a morphism `V ⟶ U_i` with composite `φ`
is chosen for each `φ` that occurs, then to put it before each tuple is a contracting homotopy.

## Main results

* `DCAG.CechSite.integralCechComplex_homology_isZero`: the homology of the integral Čech complex
  vanishes in positive degrees.

## References

* [Stacks Project, Tag 03AT](https://stacks.math.columbia.edu/tag/03AT)
-/

@[expose] public noncomputable section

universe w v u a

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite Simplicial

variable {C : Type u} [Category.{v} C] {X : C}

section Realization

variable [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v a})]

/-- The generator of `(⨁ ℤ_{U_i})(V)` given by `g : V ⟶ U_i`. -/
private def realizationOf {V : C} (Z : FormalCoproduct.{w} (Over X)) (i : Z.I)
    (g : V ⟶ (Z.obj i).left) : (integralCechRealization.{w, v, u, a}.obj Z).obj (op V) :=
  (Sigma.ι (fun i ↦ freeAbelianYoneda.{v, u, a}.obj (Z.obj i).left) i).app (op V)
    (FreeAbelianGroup.of (ULift.up g))

private theorem map_realizationOf {V : C} {Z Z' : FormalCoproduct.{w} (Over X)} (h : Z ⟶ Z')
    (i : Z.I) (g : V ⟶ (Z.obj i).left) :
    (integralCechRealization.{w, v, u, a}.map h).app (op V) (realizationOf Z i g) =
      realizationOf Z' (h.f i) (g ≫ (h.φ i).left) := by
  have hι : Sigma.ι (fun i ↦ freeAbelianYoneda.{v, u, a}.obj (Z.obj i).left) i ≫
      integralCechRealization.{w, v, u, a}.map h = freeAbelianYoneda.map (h.φ i).left ≫
        Sigma.ι (fun i ↦ freeAbelianYoneda.{v, u, a}.obj (Z'.obj i).left) (h.f i) :=
    Sigma.ι_comp_desc _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hι (op V))
    (FreeAbelianGroup.of (ULift.up g))

private theorem exists_realization_desc {V : C} (Z : FormalCoproduct.{w} (Over X))
    {B : AddCommGrpCat.{max v a}} (b : ∀ i, (V ⟶ (Z.obj i).left) → B) :
    ∃ f : (integralCechRealization.{w, v, u, a}.obj Z).obj (op V) ⟶ B,
      ∀ i g, f (realizationOf Z i g) = b i g := by
  let F := fun i ↦ freeAbelianYoneda.{v, u, a}.obj (Z.obj i).left
  let ev := (evaluation Cᵒᵖ AddCommGrpCat.{max v a}).obj (op V)
  have : PreservesColimit (Discrete.functor F) ev := inferInstance
  let c : Cocone (Discrete.functor F ⋙ ev) := ⟨B, Discrete.natTrans fun i ↦
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun g ↦ b i.as g.down)⟩
  refine ⟨(isColimitOfPreserves ev (colimit.isColimit (Discrete.functor F))).desc c, fun i g ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((isColimitOfPreserves ev
    (colimit.isColimit (Discrete.functor F))).fac c ⟨i⟩) (FreeAbelianGroup.of (ULift.up g))).trans
      (FreeAbelianGroup.lift_apply_of _ _)

private theorem realization_hom_ext {V : C} (Z : FormalCoproduct.{w} (Over X))
    {B : AddCommGrpCat.{max v a}}
    {f f' : (integralCechRealization.{w, v, u, a}.obj Z).obj (op V) ⟶ B}
    (h : ∀ i g, f (realizationOf Z i g) = f' (realizationOf Z i g)) : f = f' := by
  let F := fun i ↦ freeAbelianYoneda.{v, u, a}.obj (Z.obj i).left
  let ev := (evaluation Cᵒᵖ AddCommGrpCat.{max v a}).obj (op V)
  have : PreservesColimit (Discrete.functor F) ev := inferInstance
  exact (isColimitOfPreserves ev (colimit.isColimit (Discrete.functor F))).hom_ext fun i ↦
    AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun g ↦ h i.as g.down)

end Realization

section Tuples

variable (E : PreZeroHypercover.{w} X) (V : C)

/-- The tuples `(g_0, …, g_n)` of morphisms `g_k : V ⟶ U_{i_k}` with the same composite `V ⟶ X`. -/
private def Tuple (n : ℕ) : Type (max w v) :=
  {t : Fin (n + 1) → Σ i : E.I₀, V ⟶ E.X i //
    ∀ k l, (t k).2 ≫ E.f (t k).1 = (t l).2 ≫ E.f (t l).1}

/-- The morphisms `V ⟶ X` that factor through a member of the family. -/
private def Factoring : Type v :=
  {φ : V ⟶ X // ∃ p : Σ i : E.I₀, V ⟶ E.X i, p.2 ≫ E.f p.1 = φ}

variable {E V}

/-- The composite `V ⟶ X` of a tuple. -/
private def Tuple.base {n : ℕ} (t : Tuple E V n) : Factoring E V :=
  ⟨(t.1 0).2 ≫ E.f (t.1 0).1, t.1 0, rfl⟩

/-- The tuple with the members `t (h k)`. -/
private def Tuple.comp {n m : ℕ} (t : Tuple E V n) (h : Fin (m + 1) → Fin (n + 1)) : Tuple E V m :=
  ⟨fun k ↦ t.1 (h k), fun _ _ ↦ t.2 _ _⟩

private theorem Tuple.base_comp {n m : ℕ} (t : Tuple E V n) (h : Fin (m + 1) → Fin (n + 1)) :
    (t.comp h).base = t.base :=
  Subtype.ext (t.2 _ _)

/-- The tuple with the chosen morphism of the composite `φ` as its only member. -/
private def Factoring.tuple (φ : Factoring E V) : Tuple E V 0 :=
  ⟨fun _ ↦ φ.2.choose, fun _ _ ↦ rfl⟩

private theorem Factoring.base_tuple (φ : Factoring E V) : φ.tuple.base = φ :=
  Subtype.ext φ.2.choose_spec

/-- The tuple `t` with the chosen morphism of its composite before it. -/
private def Tuple.cons {n : ℕ} (t : Tuple E V n) : Tuple E V (n + 1) :=
  ⟨Fin.cons t.base.2.choose t.1, by
    have h : ∀ k : Fin (n + 2), ((Fin.cons t.base.2.choose t.1 : Fin (n + 2) → _) k).2 ≫
        E.f ((Fin.cons t.base.2.choose t.1 : Fin (n + 2) → _) k).1 = t.base.1 :=
      Fin.cases t.base.2.choose_spec fun k ↦ t.2 k 0
    exact fun k l ↦ (h k).trans (h l).symm⟩

private theorem Tuple.cons_comp_succAbove_zero {n : ℕ} (t : Tuple E V n) :
    t.cons.comp (Fin.succAbove 0) = t :=
  Subtype.ext (funext fun k ↦ by simp [Tuple.cons, Tuple.comp])

private theorem Tuple.cons_comp_succAbove_one (t : Tuple E V 0) :
    t.cons.comp (Fin.succAbove 1) = t.base.tuple :=
  Subtype.ext (funext fun k ↦ by
    simp [Tuple.cons, Tuple.comp, Factoring.tuple, Fin.fin_one_eq_zero k])

/-- To put the chosen morphism before a tuple commutes with the reindexing of tuples. -/
private theorem Tuple.cons_comp {n m : ℕ} (t : Tuple E V n) (h : Fin (m + 1) → Fin (n + 1))
    (h' : Fin (m + 2) → Fin (n + 2)) (h₀ : h' 0 = 0)
    (h₁ : ∀ k : Fin (m + 1), h' k.succ = (h k).succ) :
    t.cons.comp h' = (t.comp h).cons :=
  Subtype.ext (funext <| Fin.cases
    (by simpa [Tuple.cons, Tuple.comp, h₀] using
      congrArg (fun φ : Factoring E V ↦ φ.2.choose) (t.base_comp h).symm)
    fun k ↦ by simp [Tuple.cons, Tuple.comp, h₁])

end Tuples

section Generators

variable (E : PreZeroHypercover.{w} X) {V : C}
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]

/-- The morphism from `V` to the fibre product given by a tuple. -/
private def Tuple.lift {n : ℕ} (t : Tuple E V n) :
    V ⟶ (∏ᶜ fun k ↦ Over.mk (E.f (t.1 k).1)).left :=
  (Pi.lift fun k ↦
    (Over.homMk (t.1 k).2 (t.2 k 0) : Over.mk t.base.1 ⟶ Over.mk (E.f (t.1 k).1))).left

private theorem Tuple.lift_comp_π {n : ℕ} (t : Tuple E V n) (k : Fin (n + 1)) :
    t.lift E ≫ (Pi.π (fun k ↦ Over.mk (E.f (t.1 k).1)) k).left = (t.1 k).2 :=
  congrArg (·.left) (Pi.lift_comp_π (fun k ↦
    (Over.homMk (t.1 k).2 (t.2 k 0) : Over.mk t.base.1 ⟶ Over.mk (E.f (t.1 k).1))) k)

private theorem hom_ext_left {n : ℕ} {i : Fin (n + 1) → E.I₀}
    {g g' : V ⟶ (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left}
    (h : ∀ k, g ≫ (Pi.π (fun k ↦ Over.mk (E.f (i k))) k).left =
      g' ≫ (Pi.π (fun k ↦ Over.mk (E.f (i k))) k).left) : g = g' := by
  have hg : g' ≫ (∏ᶜ fun k ↦ Over.mk (E.f (i k))).hom =
      g ≫ (∏ᶜ fun k ↦ Over.mk (E.f (i k))).hom := by
    rw [← Over.w (Pi.π (fun k ↦ Over.mk (E.f (i k))) 0), ← Category.assoc, ← h, Category.assoc]
  exact congrArg (·.left) (Pi.hom_ext (Over.homMk g : Over.mk (g ≫ _) ⟶ _) (Over.homMk g' hg)
    fun k ↦ Over.OverMorphism.ext (h k))

/-- The tuple given by a morphism from `V` to a fibre product. -/
private def tupleOfHom {n : ℕ} (i : Fin (n + 1) → E.I₀)
    (g : V ⟶ (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left) : Tuple E V n :=
  ⟨fun k ↦ ⟨i k, g ≫ (Pi.π (fun k ↦ Over.mk (E.f (i k))) k).left⟩, fun k l ↦
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ((Over.w (Pi.π _ k)).trans
      (Over.w (Pi.π (fun k ↦ Over.mk (E.f (i k))) l)).symm)).trans (Category.assoc _ _ _).symm)⟩

private theorem lift_tupleOfHom {n : ℕ} (i : Fin (n + 1) → E.I₀)
    (g : V ⟶ (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left) : (tupleOfHom E i g).lift E = g :=
  hom_ext_left E ((tupleOfHom E i g).lift_comp_π E)

private theorem tupleOfHom_lift {n : ℕ} (t : Tuple E V n) : tupleOfHom E _ (t.lift E) = t :=
  Subtype.ext (funext fun k ↦ Sigma.ext rfl (heq_of_eq (t.lift_comp_π E k)))

variable [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v a})]

/-- The value at `V` of the integral Čech complex in degree `n`. -/
private abbrev cechValue (V : C) (n : ℕ) : AddCommGrpCat.{max v a} :=
  ((integralCechSimplicialObject.{w, v, u, a} E).obj (op ⦋n⦌)).obj (op V)

/-- The generator given by a tuple. -/
private def Tuple.of {n : ℕ} (t : Tuple E V n) : cechValue.{w, v, u, a} E V n :=
  realizationOf (cechFormalCoproduct E (Fin (n + 1))) (fun k ↦ (t.1 k).1) (t.lift E)

private theorem Tuple.map_of {n m : ℕ} (t : Tuple E V n) (h : ⦋m⦌ ⟶ ⦋n⦌) :
    ((integralCechSimplicialObject.{w, v, u, a} E).map h.op).app (op V) (t.of E) =
      (t.comp h.toOrderHom).of E := by
  refine (map_realizationOf _ _ _).trans (congrArg (realizationOf _ _) (hom_ext_left E fun k ↦ ?_))
  have hφ := congrArg (·.left) (cechFormalCoproductMap_φ_comp_π E h.toOrderHom
    (fun k ↦ (t.1 k).1) k)
  refine ((Category.assoc _ _ _).trans (congrArg (t.lift E ≫ ·) hφ)).trans ?_
  exact (t.lift_comp_π E _).trans ((t.comp h.toOrderHom).lift_comp_π E k).symm

private theorem cechValue_hom_ext {n : ℕ} {B : AddCommGrpCat.{max v a}}
    {f f' : cechValue.{w, v, u, a} E V n ⟶ B}
    (h : ∀ t : Tuple E V n, f (t.of E) = f' (t.of E)) : f = f' :=
  realization_hom_ext (cechFormalCoproduct E (Fin (n + 1))) fun i g ↦ by
    have h := h (tupleOfHom E i g)
    rwa [Tuple.of, lift_tupleOfHom] at h

private theorem exists_cechValue_desc {n : ℕ} {B : AddCommGrpCat.{max v a}}
    (b : Tuple E V n → B) :
    ∃ f : cechValue.{w, v, u, a} E V n ⟶ B, ∀ t : Tuple E V n, f (t.of E) = b t := by
  obtain ⟨f, hf⟩ := exists_realization_desc (cechFormalCoproduct E (Fin (n + 1)))
    fun i g ↦ b (tupleOfHom E i g)
  exact ⟨f, fun t ↦ (hf _ _).trans (congrArg b (tupleOfHom_lift E t))⟩

/-- The augmentation of the value at `V` of the integral Čech complex: it takes the generator of a
tuple to that of the composite `V ⟶ X`. -/
private def augmentation (n : ℕ) :
    cechValue.{w, v, u, a} E V n ⟶ AddCommGrpCat.free.obj (ULift.{a} (Factoring E V)) :=
  (exists_cechValue_desc E (B := AddCommGrpCat.free.obj _) fun t ↦
    FreeAbelianGroup.of (ULift.up t.base)).choose

private theorem augmentation_of {n : ℕ} (t : Tuple E V n) :
    augmentation.{w, v, u, a} E n (t.of E) = FreeAbelianGroup.of (ULift.up t.base) :=
  (exists_cechValue_desc E (B := AddCommGrpCat.free.obj _) fun t ↦
    FreeAbelianGroup.of (ULift.up t.base)).choose_spec t

/-- The morphism that puts the chosen morphism before each tuple. -/
private def contraction (n : ℕ) :
    cechValue.{w, v, u, a} E V n ⟶ cechValue.{w, v, u, a} E V (n + 1) :=
  (exists_cechValue_desc E fun t ↦ t.cons.of E).choose

private theorem contraction_of {n : ℕ} (t : Tuple E V n) :
    contraction.{w, v, u, a} E n (t.of E) = t.cons.of E :=
  (exists_cechValue_desc E fun t ↦ t.cons.of E).choose_spec t

/-- The morphism that takes the generator of `φ : V ⟶ X` to that of the chosen morphism. -/
private def sectionOfAugmentation :
    AddCommGrpCat.free.obj (ULift.{a} (Factoring E V)) ⟶ cechValue.{w, v, u, a} E V 0 :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun φ ↦ φ.down.tuple.of E)

private theorem sectionOfAugmentation_of (φ : Factoring E V) :
    sectionOfAugmentation.{w, v, u, a} E (FreeAbelianGroup.of (ULift.up φ)) = φ.tuple.of E :=
  FreeAbelianGroup.lift_apply_of _ _

private theorem contraction_comp_map {n m : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (h' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h₀ : h'.toOrderHom 0 = 0) (h₁ : ∀ k, h'.toOrderHom (Fin.succ k) = (h.toOrderHom k).succ) :
    contraction.{w, v, u, a} E n ≫ ((integralCechSimplicialObject.{w, v, u, a} E).map h'.op).app
        (op V) =
      ((integralCechSimplicialObject.{w, v, u, a} E).map h.op).app (op V) ≫ contraction E m :=
  cechValue_hom_ext E fun t ↦
    ((congrArg _ (contraction_of E t)).trans (t.cons.map_of E h')).trans
      ((congrArg (Tuple.of E) (t.cons_comp h.toOrderHom h'.toOrderHom h₀ h₁)).trans
        ((congrArg _ (t.map_of E h)).trans (contraction_of E _)).symm)

variable (V)

/-- The value at `V` of the integral Čech complex, with the augmentation to the free abelian group
on the morphisms `V ⟶ X` that factor through a member of the family. -/
private def augmentedCechValue : SimplicialObject.Augmented AddCommGrpCat.{max v a} where
  left := integralCechSimplicialObject.{w, v, u, a} E ⋙ (evaluation _ _).obj (op V)
  right := AddCommGrpCat.free.obj (ULift.{a} (Factoring E V))
  hom :=
    { app n := augmentation E n.unop.len
      naturality _ m h := cechValue_hom_ext E fun t ↦
        ((congrArg (augmentation E m.unop.len) (t.map_of E h.unop)).trans
          (augmentation_of E _)).trans ((congrArg (fun φ ↦ FreeAbelianGroup.of (ULift.up φ))
            (t.base_comp _)).trans (augmentation_of E t).symm) }

/-- The chosen morphisms give an extra degeneracy. -/
private def extraDegeneracyCechValue : (augmentedCechValue.{w, v, u, a} E V).ExtraDegeneracy where
  s' := sectionOfAugmentation E
  s := contraction E
  s'_comp_ε := AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun φ ↦
    ((congrArg (augmentation E 0) (sectionOfAugmentation_of E φ.down)).trans
      (augmentation_of E _)).trans
        (congrArg (fun φ ↦ FreeAbelianGroup.of (ULift.up φ)) φ.down.base_tuple))
  s₀_comp_δ₁ := cechValue_hom_ext E fun t ↦
    ((congrArg _ (contraction_of E t)).trans (t.cons.map_of E (SimplexCategory.δ 1))).trans
      ((congrArg (Tuple.of E) t.cons_comp_succAbove_one).trans
        ((congrArg (sectionOfAugmentation E) (augmentation_of E t)).trans
          (sectionOfAugmentation_of E t.base)).symm)
  s_comp_δ₀ n := cechValue_hom_ext E fun t ↦
    ((congrArg _ (contraction_of E t)).trans (t.cons.map_of E (SimplexCategory.δ 0))).trans
      (congrArg (Tuple.of E) t.cons_comp_succAbove_zero)
  s_comp_δ n i := contraction_comp_map E (SimplexCategory.δ i) (SimplexCategory.δ i.succ)
    (Fin.succ_succAbove_zero i) (Fin.succ_succAbove_succ i)
  s_comp_σ n i := contraction_comp_map E (SimplexCategory.σ i) (SimplexCategory.σ i.succ)
    (by simp [SimplexCategory.σ]) (Fin.succ_predAbove_succ i)

end Generators

/-- The homology of the integral Čech complex vanishes in positive degrees. -/
@[stacks 03AT, stacks 03OQ, sga "4 V 1.11" "partial"]
theorem integralCechComplex_homology_isZero (E : PreZeroHypercover.{w} X)
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v a})]
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]
    (n : ℕ) (hn : 0 < n) : IsZero ((integralCechComplex.{w, v, u, a} E).homology n) := by
  refine (Functor.isZero_iff _).2 fun V ↦ ?_
  let ev := (evaluation Cᵒᵖ AddCommGrpCat.{max v a}).obj V
  have e : (ev.mapHomologicalComplex _).obj (integralCechComplex.{w, v, u, a} E) ≅
      AlternatingFaceMapComplex.obj (augmentedCechValue.{w, v, u, a} E V.unop).left :=
    (alternatingFaceMapComplexCompMapHomologicalComplexIso ev).app _
  have h := (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
    (augmentedCechValue.{w, v, u, a} E V.unop).right n hn.ne').of_iso
      ((extraDegeneracyCechValue.{w, v, u, a} E V.unop).homotopyEquiv.toHomologyIso n)
  exact (h.of_iso (HomologicalComplex.homologyMapIso e n)).of_iso
    (((integralCechComplex.{w, v, u, a} E).sc n).mapHomologyIso ev).symm

end DCAG.CechSite
