/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Extensions of sheaves of modules of finite type

## Main definitions

* `DCAG.SheafOfModules.IsFiniteTypeAt`: a module has finitely many generators near `x`.

## Main results

* `DCAG.SheafOfModules.epi_freeSumHom`: Let `M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be exact. Generators of `M₁` and
  lifts of generators of `M₃` generate `M₂`.
* `DCAG.SheafOfModules.isFiniteType_of_epi`: a quotient of a module of finite type is of finite
  type.
* `DCAG.SheafOfModules.isFiniteType_of_forall_isFiniteTypeAt`: a module that is of finite type at
  every point is of finite type.
* `DCAG.SheafOfModules.isFiniteType_middle_of_shortExact`: an extension of modules of finite type is
  of finite type.

## References

* [Stacks Project, Tag 01B7](https://stacks.math.columbia.edu/tag/01B7)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace SheafOfModules

universe v u u'

namespace DCAG.SheafOfModules

/-! ### Sections of a restriction -/

section Eval

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R} {V : C}

/-- The section over `V` of a global section of the restriction to `V`. -/
noncomputable def evalOver (s : (M.over V).sections) : M.val.presheaf.obj (op V) :=
  s.val (op (Over.mk (𝟙 V)))

/-- The global section of the restriction to `V` of a section over `V`. -/
noncomputable def mkOver (t : M.val.presheaf.obj (op V)) : (M.over V).sections :=
  PresheafOfModules.sectionsMk (fun W ↦ M.val.presheaf.map (W.unop.hom).op t) (by
    intro W W' φ
    change M.val.presheaf.map (φ.unop.left).op (M.val.presheaf.map (W.unop.hom).op t)
      = M.val.presheaf.map (W'.unop.hom).op t
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Over.w φ.unop])

/-- The map `evalOver` is a left inverse of `mkOver`. -/
@[simp]
lemma evalOver_mkOver (t : M.val.presheaf.obj (op V)) :
    evalOver (mkOver (M := M) (V := V) t) = t :=
  Functor.map_id_apply M.val.presheaf (op V) t

/-- The map `evalOver` is a right inverse of `mkOver`. -/
lemma mkOver_evalOver (s : (M.over V).sections) : mkOver (evalOver s) = s := by
  apply PresheafOfModules.sections_ext
  rintro ⟨W⟩
  exact s.property (Over.homMk W.hom (Category.comp_id _) : W ⟶ Over.mk (𝟙 V)).op

/-- The map `evalOver` is injective. -/
lemma evalOver_injective : Function.Injective (evalOver (M := M) (V := V)) := fun s s' h ↦ by
  rw [← mkOver_evalOver s, ← mkOver_evalOver s', h]

variable (M N) in
/-- The underlying morphism of presheaves of abelian groups of a morphism of sheaves of modules.
Sections and their restrictions are read off at this level: the restriction maps of a presheaf of
*modules* are semilinear, so their codomain carries a `ModuleCat.restrictScalars` wrapper which
blocks rewriting, whereas the underlying presheaf of abelian groups has none. -/
noncomputable abbrev toAb (h : M ⟶ N) : M.val.presheaf ⟶ N.val.presheaf :=
  (PresheafOfModules.toPresheaf R.obj).map h.val

/-- The map `evalOver` is natural in the module. -/
lemma evalOver_sectionsMap (h : M ⟶ N) (s : (M.over V).sections) :
    evalOver (SheafOfModules.sectionsMap (h.over V) s) = (toAb M N h).app (op V) (evalOver s) :=
  rfl

end Eval

/-! ### Morphisms out of a free sheaf of modules -/

section Free

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M : SheafOfModules.{u} R} {A B : Type u}

/-- The morphism from the free module on `A ⊕ B` that two morphisms give. -/
noncomputable def freeSumHom (p : free A ⟶ M) (q : free B ⟶ M) : free (A ⊕ B) ⟶ M :=
  M.freeHomEquiv.symm (Sum.elim (M.freeHomEquiv p) (M.freeHomEquiv q))

/-- The restriction of `freeSumHom` to the first summand. -/
@[reassoc (attr := simp)]
lemma freeMap_inl_freeSumHom (p : free A ⟶ M) (q : free B ⟶ M) :
    freeMap Sum.inl ≫ freeSumHom p q = p :=
  M.freeHomEquiv.injective (funext fun a ↦ by
    rw [freeHomEquiv_comp_apply, freeHomEquiv_freeMap]
    exact sectionsMap_freeHomEquiv_symm_freeSection _ (Sum.inl a))

/-- The restriction of `freeSumHom` to the second summand. -/
@[reassoc (attr := simp)]
lemma freeMap_inr_freeSumHom (p : free A ⟶ M) (q : free B ⟶ M) :
    freeMap Sum.inr ≫ freeSumHom p q = q :=
  M.freeHomEquiv.injective (funext fun b ↦ by
    rw [freeHomEquiv_comp_apply, freeHomEquiv_freeMap]
    exact sectionsMap_freeHomEquiv_symm_freeSection _ (Sum.inr b))

/-- The generating sections that an epimorphism from a free module gives. -/
@[simps I s]
noncomputable def generatingSectionsOfEpi {I : Type u} (p : free I ⟶ M) [Epi p] :
    M.GeneratingSections where
  I := I
  s := M.freeHomEquiv p
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

/-- The generating sections attached to an epimorphism out of a free sheaf of modules on a finite
type are of finite type. -/
instance {I : Type u} (p : free I ⟶ M) [Epi p] [Finite I] :
    (generatingSectionsOfEpi p).IsFiniteType :=
  ⟨inferInstanceAs (Finite I)⟩

end Free

/-! ### The categorical core -/

section Core

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be exact.  Generators of `M₁` and lifts of generators of `M₃` generate
`M₂`. -/
theorem epi_freeSumHom {M₁ M₂ M₃ : SheafOfModules.{u} R} {f : M₁ ⟶ M₂} {g : M₂ ⟶ M₃}
    {hfg : f ≫ g = 0} (hg : IsColimit (CokernelCofork.ofπ g hfg))
    {A B : Type u} (p : free A ⟶ M₁) [Epi p] (l : free B ⟶ M₂) [Epi (l ≫ g)] :
    Epi (freeSumHom (p ≫ f) l) := by
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z h hh
  have h1 : f ≫ h = 0 := (cancel_epi p).mp <| by
    simpa [hh] using (freeMap_inl_freeSumHom_assoc (p ≫ f) l h).symm
  have hgd : g ≫ hg.desc (CokernelCofork.ofπ h h1) = h := Cofork.IsColimit.π_desc hg
  have h2 : hg.desc (CokernelCofork.ofπ h h1) = 0 := (cancel_epi (l ≫ g)).mp <| by
    simpa [hgd, hh] using (freeMap_inr_freeSumHom_assoc (p ≫ f) l h).symm
  rw [← hgd, h2, comp_zero]

end Core

/-! ### Restriction along a morphism of the site -/

section Restrict

variable {C : Type u'} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (X : C), HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ (X : C), (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction to an object is a left adjoint. -/
noncomputable instance isLeftAdjoint_overFunctor (W : C) :
    (overFunctor.{u} R W).IsLeftAdjoint :=
  inferInstanceAs (SheafOfModules.pushforward.{u} (𝟙 (R.over W))).IsLeftAdjoint

/-- The restriction to an object is additive. -/
noncomputable instance additive_overFunctor (W : C) : (overFunctor.{u} R W).Additive :=
  have : PreservesBinaryBiproducts (overFunctor.{u} R W) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

variable {M : SheafOfModules.{u} R} {I : Type u} {V W : C}

/-- The restriction of a morphism from a free module. -/
noncomputable def restrictFreeHom (f : W ⟶ V) (p : free I ⟶ M.over V) : free I ⟶ M.over W :=
  (mapFreeIso (overMap R f) I (overMapUnitIso (R := R) f).symm).hom ≫
    (overMap R f).map p ≫ ((overFunctorMap R f).app M).hom

/-- The restriction of an epimorphism from a free module is an epimorphism. -/
instance epi_restrictFreeHom (f : W ⟶ V) (p : free I ⟶ M.over V) [Epi p] :
    Epi (restrictFreeHom f p) := by
  unfold restrictFreeHom
  infer_instance

omit [HasBinaryProducts C] [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The sections of the restriction of a morphism from a free module are the restrictions of its
sections. -/
lemma evalOver_freeHomEquiv_restrictFreeHom (f : W ⟶ V) (p : free I ⟶ M.over V) (i : I) :
    evalOver ((M.over W).freeHomEquiv (restrictFreeHom f p) i)
      = M.val.presheaf.map f.op (evalOver ((M.over V).freeHomEquiv p i)) := by
  have key : ∀ (s : (M.over V).sections),
      s.val (op ((Over.map f).obj (Over.mk (𝟙 W))))
        = M.val.presheaf.map f.op (evalOver s) :=
    fun s ↦ (s.property (Over.homMk f (by simp) :
      (Over.map f).obj (Over.mk (𝟙 W)) ⟶ Over.mk (𝟙 V)).op).symm
  have h1 : (M.over W).freeHomEquiv (restrictFreeHom f p) i
      = (M.over W).unitHomEquiv ((overMapUnitIso (R := R) f).symm.hom ≫
        (overMap R f).map (ιFree i ≫ p) ≫ ((overFunctorMap R f).app M).hom) := by
    change (M.over W).unitHomEquiv (ιFree i ≫ restrictFreeHom f p) = _
    congr 1
    rw [restrictFreeHom, ← Category.assoc, ιFree_mapFreeIso_hom]
    simp [Functor.map_comp]
  exact (congrArg evalOver h1).trans (key ((M.over V).freeHomEquiv p i))

/-- The restriction of a cokernel is a cokernel. -/
noncomputable def isColimitCokernelCoforkOver {M₁ M₂ M₃ : SheafOfModules.{u} R} {f : M₁ ⟶ M₂}
    {g : M₂ ⟶ M₃} {hfg : f ≫ g = 0} (hg : IsColimit (CokernelCofork.ofπ g hfg)) (W : C) :
    IsColimit (CokernelCofork.ofπ (g.over W)
      (show (f.over W) ≫ (g.over W) = 0 by rw [← Functor.map_comp, hfg, Functor.map_zero])) :=
  CokernelCofork.mapIsColimit _ hg (overFunctor R W)

end Restrict

/-! ### Quotients and images -/

section Image

variable {C : Type u'} [Category.{v} C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (X : C), HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ (X : C), (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : C, PreservesColimitsOfSize.{u, u} (overFunctor.{u} R V)]
  {M N : SheafOfModules.{u} R}

/-- The restriction to an object preserves epimorphisms. -/
noncomputable local instance preservesEpimorphisms_overFunctor (V : C) :
    (overFunctor.{u} R V).PreservesEpimorphisms := by
  have : PreservesColimitsOfSize.{0, 0} (overFunctor.{u} R V) :=
    preservesColimitsOfSize_shrink _
  have : PreservesColimitsOfShape WalkingSpan (overFunctor.{u} R V) := inferInstance
  infer_instance

/-- Local generators of a quotient from those of the module. -/
noncomputable def localGeneratorsDataOfEpi (σ : M.LocalGeneratorsData) (p : M ⟶ N) [Epi p] :
    N.LocalGeneratorsData where
  I := σ.I
  X := σ.X
  coversTop := σ.coversTop
  generators i := (σ.generators i).ofEpi (p.over (σ.X i))

/-- The local generators `localGeneratorsDataOfEpi` are of finite type if the given ones are. -/
instance isFiniteType_localGeneratorsDataOfEpi (σ : M.LocalGeneratorsData) (p : M ⟶ N) [Epi p]
    [h : σ.IsFiniteType] : (localGeneratorsDataOfEpi σ p).IsFiniteType where
  isFiniteType i :=
    have := h.isFiniteType i
    inferInstanceAs ((σ.generators i).ofEpi (p.over (σ.X i))).IsFiniteType

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A quotient of a module of finite type is of finite type. -/
theorem isFiniteType_of_epi (p : M ⟶ N) [Epi p] (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  exact { exists_localGeneratorsData :=
    Exists.intro (localGeneratorsDataOfEpi σ p) inferInstance }

end Image

/-! ### Finite type is a pointwise condition on a space -/

section Space

variable {T : Type u} [TopologicalSpace T]
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- A module has finitely many generators near `x`. -/
def IsFiniteTypeAt (M : SheafOfModules.{u} R) (x : T) : Prop :=
  ∃ (V : Opens T) (_ : x ∈ V) (σ : (M.over V).GeneratingSections), σ.IsFiniteType

/-- A module of finite type is so at every point. -/
lemma isFiniteTypeAt_of_isFiniteType (M : SheafOfModules.{u} R) (hM : M.IsFiniteType) (x : T) :
    IsFiniteTypeAt M x := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  obtain ⟨U, _, ⟨i, ⟨j⟩⟩, hxU⟩ := σ.coversTop ⊤ x (by trivial)
  exact ⟨σ.X i, leOfHom j hxU, σ.generators i, hσ.isFiniteType i⟩

/-- Local generators from generators near every point. -/
noncomputable def localGeneratorsDataOfPointwise {M : SheafOfModules.{u} R} (V : T → Opens T)
    (hV : ∀ x, x ∈ V x) (σ : ∀ x, (M.over (V x)).GeneratingSections) :
    SheafOfModules.LocalGeneratorsData M where
  I := T
  X := V
  coversTop Z y hyZ := ⟨V y ⊓ Z, homOfLE inf_le_right, ⟨y, ⟨homOfLE inf_le_left⟩⟩, hV y, hyZ⟩
  generators := σ

/-- A module that is of finite type at every point is of finite type. -/
lemma isFiniteType_of_forall_isFiniteTypeAt (M : SheafOfModules.{u} R)
    (h : ∀ x : T, IsFiniteTypeAt M x) : M.IsFiniteType := by
  choose V hxV σ hσ using h
  have hlgd : (localGeneratorsDataOfPointwise (M := M) V hxV σ).IsFiniteType := by
    constructor
    exact hσ
  exact { exists_localGeneratorsData :=
    Exists.intro (localGeneratorsDataOfPointwise (M := M) V hxV σ) hlgd }

/-! ### Local lifting of sections through an epimorphism -/

variable {M N : SheafOfModules.{u} R}

/-- A section lifts along an epimorphism near every point. -/
lemma exists_lift_of_epi (g : M ⟶ N) [Epi g] {U : Opens T} (t : N.val.presheaf.obj (op U))
    (x : T) (hxU : x ∈ U) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧ ∃ w : M.val.presheaf.obj (op V),
      (toAb M N g).app (op V) w = N.val.presheaf.map (homOfLE hVU).op t := by
  obtain ⟨S, hS, hS'⟩ := EpiMono.exists_covering_of_epi g t
  obtain ⟨V, j, hj, hxV⟩ := hS x hxU
  obtain ⟨w, hw⟩ := hS' j hj
  exact ⟨V, leOfHom j, hxV, w, hw⟩

/-- The restriction of a lift is a lift of the restriction. -/
private lemma lift_restrict (g : M ⟶ N) {U V W : Opens T} (hVU : V ≤ U) (hWV : W ≤ V)
    (hWU : W ≤ U) (t : N.val.presheaf.obj (op U)) (w : M.val.presheaf.obj (op V))
    (hw : (toAb M N g).app (op V) w = N.val.presheaf.map (homOfLE hVU).op t) :
    (toAb M N g).app (op W) (M.val.presheaf.map (homOfLE hWV).op w)
      = N.val.presheaf.map (homOfLE hWU).op t := by
  rw [← ConcreteCategory.comp_apply, (toAb M N g).naturality (homOfLE hWV).op,
    ConcreteCategory.comp_apply, hw, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

/-- Finitely many sections lift along an epimorphism near every point. -/
lemma exists_lifts_of_epi (g : M ⟶ N) [Epi g] {U : Opens T} {B : Type u} [Finite B]
    (t : B → N.val.presheaf.obj (op U)) (x : T) (hxU : x ∈ U) :
    ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧ ∃ w : B → M.val.presheaf.obj (op V),
      ∀ b, (toAb M N g).app (op V) (w b) = N.val.presheaf.map (homOfLE hVU).op (t b) := by
  classical
  suffices H : ∀ (s : Finset B), ∃ (V : Opens T) (hVU : V ≤ U), x ∈ V ∧
      ∃ w : B → M.val.presheaf.obj (op V),
        ∀ b ∈ s, (toAb M N g).app (op V) (w b)
          = N.val.presheaf.map (homOfLE hVU).op (t b) by
    have := Fintype.ofFinite B
    obtain ⟨V, hVU, hxV, w, hw⟩ := H Finset.univ
    exact ⟨V, hVU, hxV, w, fun b ↦ hw b (Finset.mem_univ b)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨U, le_refl U, hxU, fun _ ↦ 0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨V, hVU, hxV, w, hw⟩ := ih
    obtain ⟨V', hV'U, hxV', w', hw'⟩ := exists_lift_of_epi g (t a) x hxU
    refine ⟨V ⊓ V', le_trans inf_le_left hVU, ⟨hxV, hxV'⟩,
      Function.update
        (fun b ↦ M.val.presheaf.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op (w b)) a
        (M.val.presheaf.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op w'), ?_⟩
    intro b hb
    by_cases hba : b = a
    · subst hba
      rw [Function.update_self]
      exact lift_restrict g hV'U (inf_le_right : V ⊓ V' ≤ V')
        (le_trans inf_le_left hVU) (t b) w' hw'
    · rw [Function.update_of_ne hba]
      exact lift_restrict g hVU (inf_le_left : V ⊓ V' ≤ V) (le_trans inf_le_left hVU) (t b) (w b)
        (hw b ((Finset.mem_insert.mp hb).resolve_left hba))

/-! ### Extensions of modules of finite type -/

/-- An extension of modules of finite type is of finite type. -/
@[stacks 01B7 "finite_type_extension", sga "6 I 3.3" "c) finite type"]
theorem isFiniteType_middle_of_shortExact (S : ShortComplex (SheafOfModules.{u} R))
    (hS : S.ShortExact) (h₁ : S.X₁.IsFiniteType) (h₃ : S.X₃.IsFiniteType) :
    S.X₂.IsFiniteType := by
  have hg : Epi S.g := hS.epi_g
  refine isFiniteType_of_forall_isFiniteTypeAt _ fun x ↦ ?_
  obtain ⟨V₁, hxV₁, σ₁, hσ₁⟩ := isFiniteTypeAt_of_isFiniteType _ h₁ x
  obtain ⟨V₃, hxV₃, σ₃, hσ₃⟩ := isFiniteTypeAt_of_isFiniteType _ h₃ x
  have hf₁ : Finite σ₁.I := hσ₁.finite
  have hf₃ : Finite σ₃.I := hσ₃.finite
  set V : Opens T := V₁ ⊓ V₃
  have hxV : x ∈ V := ⟨hxV₁, hxV₃⟩
  set q : free σ₃.I ⟶ S.X₃.over V :=
    restrictFreeHom (M := S.X₃) (homOfLE (inf_le_right : V ≤ V₃)) σ₃.π
  obtain ⟨W, hWV, hxW, w, hw⟩ := exists_lifts_of_epi S.g
    (fun b ↦ evalOver ((S.X₃.over V).freeHomEquiv q b)) x hxV
  set p : free σ₁.I ⟶ S.X₁.over W :=
    restrictFreeHom (M := S.X₁) (homOfLE (le_trans hWV inf_le_left : W ≤ V₁)) σ₁.π
  set l : free σ₃.I ⟶ S.X₂.over W :=
    (S.X₂.over W).freeHomEquiv.symm (fun b ↦ mkOver (w b)) with hl
  have hlq : l ≫ (S.g.over W) = restrictFreeHom (M := S.X₃) (homOfLE hWV) q := by
    refine (S.X₃.over W).freeHomEquiv.injective (funext fun b ↦ evalOver_injective ?_)
    rw [freeHomEquiv_comp_apply, hl, Equiv.apply_symm_apply, evalOver_sectionsMap,
      evalOver_mkOver]
    exact (hw b).trans
      (evalOver_freeHomEquiv_restrictFreeHom (M := S.X₃) (homOfLE hWV) q b).symm
  have hepi : Epi (l ≫ (S.g.over W)) := by
    rw [hlq]
    infer_instance
  have : Epi (freeSumHom (p ≫ (S.f.over W)) l) :=
    epi_freeSumHom (isColimitCokernelCoforkOver hS.gIsCokernel W) p l
  exact ⟨W, hxW, generatingSectionsOfEpi (freeSumHom (p ≫ (S.f.over W)) l),
    ⟨inferInstanceAs (Finite (σ₁.I ⊕ σ₃.I))⟩⟩

end Space

end DCAG.SheafOfModules

end
