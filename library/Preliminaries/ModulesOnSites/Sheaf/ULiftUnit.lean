/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ULiftUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnitULift
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Maps out of the universe-lifted unit object

Let `R : Sheaf J RingCat.{u}` be a sheaf of rings on a site and let
`DCAG.SheafOfModules.moduleULift` be the sectionwise universe lift of sheaves of modules. The
lift `uliftUnit R` of the unit object `SheafOfModules.unit R` to module universe `max u t` is free
of rank one: a morphism out of it is the same as a section of the target.

At an arbitrary module universe we also construct the local closure of a submodule of the
underlying presheaf of a sheaf of modules, the image factorisation of a morphism of sheaves of
modules through the local closure of its range, and the sectionwise kernel as a submodule of a
sheaf, and we give conditions under which the universe lift preserves cokernels and short exact
sequences.

## Main definitions

* `DCAG.SheafOfModules.moduleULiftFullyFaithful`: the sectionwise universe lift of sheaves of
  modules is fully faithful.
* `DCAG.SheafOfModules.localClosure`: the local closure of a submodule of the underlying
  presheaf of a sheaf of modules, as a submodule of the sheaf.
* `DCAG.SheafOfModules.toLocalClosureRange`: the factorisation of a morphism of sheaves of
  modules through the local closure of its sectionwise range.
* `DCAG.SheafOfModules.kerSubmodule`: the sectionwise kernel of a morphism of sheaves of
  modules, as a submodule of the source.

## Main results

* `DCAG.SheafOfModules.isColimitCokernelCoforkMapModuleULift`: the universe lift carries a
  locally surjective `π` killing `f` to a cokernel of the lift of `f`, provided every section
  killed by `π` lies in the local closure of the range of `f`.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace DCAG.SheafOfModules

universe t v u u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u})

/-- The `R(X)`-module structure on the universe-lifted sections of a presheaf of modules. -/
local instance moduleULiftModule (M : PresheafOfModules.{v} R.obj) (X : Cᵒᵖ) :
    Module (R.obj.obj X) ((M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{t}).obj X) :=
  inferInstanceAs (Module _ (ULift.{t} (M.obj X)))

/-- Raising the universe of the sections of a sheaf of modules is additive. -/
instance : (moduleULift.{t, v} R).Additive where
  map_add := by intros; ext X x; rfl

/-- Raising the universe of the sections of a sheaf of modules is fully faithful. -/
def moduleULiftFullyFaithful : (moduleULift.{t, v} R).FullyFaithful where
  preimage f :=
    ⟨{ app := fun X => (ModuleCat.fullyFaithfulUliftFunctor _).preimage (f.val.app X)
       naturality := fun g => by
         ext x
         exact congrArg ULift.down
           (congrArg (fun φ => φ (ULift.up x)) (f.val.naturality g)) }⟩

variable {R}

/-! ### Local closures of submodules, and local surjectivity of cokernel projections -/

section LocalClosure

open CategoryTheory.Limits

/-- The underlying type-valued presheaf of a sheaf of modules is a sheaf of types. -/
theorem isSheaf_forgetPresheaf (M : _root_.SheafOfModules.{v} R) :
    Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{v}) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.HasSheafCompose.isSheaf _ M.isSheaf

/-- The sectionwise range of a morphism of presheaves of modules, as a submodule of the target. -/
noncomputable def presheafRangeSubmodule {M N : PresheafOfModules.{v} R.obj} (f : M ⟶ N) :
    N.Submodule where
  obj X := LinearMap.range (f.app X).hom
  map {X Y} g := by
    rintro x ⟨m, rfl⟩
    exact ⟨M.map g m, PresheafOfModules.naturality_apply f g m⟩

/-- A section lies in `presheafRangeSubmodule f` if and only if it is a value of `f`. -/
lemma mem_presheafRangeSubmodule_obj {M N : PresheafOfModules.{v} R.obj} (f : M ⟶ N) (X : Cᵒᵖ)
    (x : N.obj X) : x ∈ (presheafRangeSubmodule f).obj X ↔ ∃ m, f.app X m = x :=
  Iff.rfl

/-- The local closure of a submodule `N` of the underlying presheaf of a sheaf of modules: the
sections lying in `N` after restriction along the arrows of some covering sieve. -/
noncomputable def localClosurePresheaf (M : _root_.SheafOfModules.{v} R)
    (N : M.val.Submodule) : M.val.Submodule where
  obj X :=
    { carrier := {s | N.toSubfunctor.sieveOfSection s ∈ J X.unop}
      zero_mem' := by
        refine J.superset_covering (fun Y g _ => ?_) (J.top_mem X.unop)
        change M.val.map g.op 0 ∈ N.obj (op Y)
        simp only [map_zero]
        exact (N.obj (op Y)).zero_mem
      add_mem' := fun {a b} ha hb => by
        refine J.superset_covering (fun Y g hg => ?_) (J.intersection_covering ha hb)
        change M.val.map g.op (a + b) ∈ N.obj (op Y)
        rw [map_add]
        exact (N.obj (op Y)).add_mem hg.1 hg.2
      smul_mem' := fun r a ha => by
        refine J.superset_covering (fun Y g hg => ?_) ha
        change M.val.map g.op (r • a) ∈ N.obj (op Y)
        rw [M.val.map_smul]
        exact (N.obj (op Y)).smul_mem _ hg }
  map {X Y} g := fun _ hs => (N.toSubfunctor.sheafify J).map g hs

/-- The local closure of a submodule of the underlying presheaf of a sheaf of modules, as a
submodule of the sheaf. -/
noncomputable def localClosure (M : _root_.SheafOfModules.{v} R) (N : M.val.Submodule) :
    M.Submodule where
  toSubmodule := localClosurePresheaf M N
  isSheaf := ((N.toSubfunctor.sheafify J).isSheaf_iff (isSheaf_forgetPresheaf M)).1
    (N.toSubfunctor.sheafify_isSheaf (isSheaf_forgetPresheaf M))

/-- A section lies in `localClosure M N` if and only if its sieve of sections in `N` is
covering. -/
lemma mem_localClosure_obj {M : _root_.SheafOfModules.{v} R} (N : M.val.Submodule) (X : Cᵒᵖ)
    (s : M.val.obj X) :
    s ∈ (localClosure M N).obj X ↔ N.toSubfunctor.sieveOfSection s ∈ J X.unop :=
  Iff.rfl

/-- A morphism of presheaves of modules all of whose sectionwise values lie in a submodule of the
target factors through that submodule. -/
noncomputable def factorThruSubmodule {M N : PresheafOfModules.{v} R.obj} (f : M ⟶ N)
    (P : N.Submodule) (h : ∀ (X : Cᵒᵖ) (m : M.obj X), f.app X m ∈ P.obj X) :
    M ⟶ P.toPresheafOfModules where
  app X := ModuleCat.ofHom (LinearMap.codRestrict (P.obj X) (f.app X).hom (h X))
  naturality {X Y} g := by
    ext m
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply f g m

/-- `factorThruSubmodule f P h` followed by the inclusion of `P` is `f`. -/
@[simp]
lemma factorThruSubmodule_ι {M N : PresheafOfModules.{v} R.obj} (f : M ⟶ N) (P : N.Submodule)
    (h : ∀ (X : Cᵒᵖ) (m : M.obj X), f.app X m ∈ P.obj X) :
    factorThruSubmodule f P h ≫ P.ι = f := by
  ext X m
  rfl

/-- A morphism of sheaves of modules all of whose sectionwise values lie in a submodule of the
target factors through that submodule. -/
noncomputable def sheafFactorThruSubmodule {G M : _root_.SheafOfModules.{v} R} (f : G ⟶ M)
    (P : M.Submodule) (h : ∀ (X : Cᵒᵖ) (m : G.val.obj X), f.val.app X m ∈ P.obj X) :
    G ⟶ P.toSheafOfModules :=
  ⟨factorThruSubmodule f.val P.toSubmodule h⟩

/-- `sheafFactorThruSubmodule f P h` followed by the inclusion of `P` is `f`. -/
@[simp]
lemma sheafFactorThruSubmodule_ι {G M : _root_.SheafOfModules.{v} R} (f : G ⟶ M)
    (P : M.Submodule) (h : ∀ (X : Cᵒᵖ) (m : G.val.obj X), f.val.app X m ∈ P.obj X) :
    sheafFactorThruSubmodule f P h ≫ P.ι = f :=
  _root_.SheafOfModules.Hom.ext (factorThruSubmodule_ι f.val P.toSubmodule h)

/-! ### The image factorisation at an arbitrary module universe -/

/-- Every value of `f` lies in the local closure of the sectionwise range of `f`. -/
theorem app_mem_localClosure_presheafRangeSubmodule {M N : _root_.SheafOfModules.{v} R}
    (f : M ⟶ N) (X : Cᵒᵖ) (m : M.val.obj X) :
    f.val.app X m ∈ (localClosure N (presheafRangeSubmodule f.val)).obj X := by
  refine J.superset_covering (fun Y g _ => ?_) (J.top_mem X.unop)
  exact ⟨M.val.map g.op m, PresheafOfModules.naturality_apply f.val g.op m⟩

/-- The factorisation of a morphism of sheaves of modules through the local closure of its
sectionwise range. -/
noncomputable def toLocalClosureRange {M N : _root_.SheafOfModules.{v} R} (f : M ⟶ N) :
    M ⟶ (localClosure N (presheafRangeSubmodule f.val)).toSheafOfModules :=
  sheafFactorThruSubmodule f _ (app_mem_localClosure_presheafRangeSubmodule f)

/-- `toLocalClosureRange f` followed by the inclusion of the local closure of the range of `f` is
`f`. -/
@[simp]
lemma toLocalClosureRange_ι {M N : _root_.SheafOfModules.{v} R} (f : M ⟶ N) :
    toLocalClosureRange f ≫ (localClosure N (presheafRangeSubmodule f.val)).ι = f :=
  sheafFactorThruSubmodule_ι f _ _

/-- The factorisation `toLocalClosureRange f` is locally surjective. -/
theorem isLocallySurjective_toLocalClosureRange {M N : _root_.SheafOfModules.{v} R} (f : M ⟶ N) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map (toLocalClosureRange f).val) := by
  refine ⟨fun {U} s => J.superset_covering (fun Y g hg => ?_) s.2⟩
  obtain ⟨m, hm⟩ := hg
  exact ⟨m, Subtype.ext hm⟩

/-- The factorisation `toLocalClosureRange f` is an epimorphism. -/
theorem epi_toLocalClosureRange {M N : _root_.SheafOfModules.{v} R} (f : M ⟶ N) :
    Epi (toLocalClosureRange f) :=
  EpiMono.epi_of_isLocallySurjective _ (isLocallySurjective_toLocalClosureRange f)

/-- The universe lift of a locally surjective morphism of sheaves of modules is locally
surjective. -/
theorem isLocallySurjective_moduleULift_map {M N : _root_.SheafOfModules.{v} R} (φ : M ⟶ N)
    (h : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map φ.val)) :
    Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map
      ((moduleULift.{t, v} R).map φ).val) := by
  refine ⟨fun {U} s => ?_⟩
  refine J.superset_covering (fun V g hg => ?_)
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R.obj).map φ.val) (U := op U)
      (ULift.down s))
  obtain ⟨u, hu⟩ := hg
  exact ⟨ULift.up u, congrArg ULift.up hu⟩

/-- Evaluation of a sheaf of modules at an object is an additive functor. -/
instance evaluationAdditive (X : Cᵒᵖ) : (_root_.SheafOfModules.evaluation.{v} R X).Additive := by
  dsimp [_root_.SheafOfModules.evaluation]
  infer_instance

/-- A monomorphism of sheaves of modules is sectionwise injective. -/
theorem injective_app_of_mono {M N : _root_.SheafOfModules.{v} R} (φ : M ⟶ N) [Mono φ]
    (X : Cᵒᵖ) : Function.Injective (φ.val.app X) := by
  have hz : kernel.ι φ = 0 :=
    (Preadditive.mono_iff_cancel_zero φ).1 inferInstance _ _ (kernel.condition φ)
  have hki : kernel.ι ((_root_.SheafOfModules.evaluation R X).map φ) = 0 := by
    rw [← PreservesKernel.iso_inv_ι (_root_.SheafOfModules.evaluation R X) φ, hz,
      Functor.map_zero, comp_zero]
  rw [← ModuleCat.mono_iff_injective, Preadditive.mono_iff_cancel_zero]
  intro _ g hg
  rw [← kernel.lift_ι ((_root_.SheafOfModules.evaluation R X).map φ) g hg, hki, comp_zero]
  rfl

/-! ### Separatedness, and killing the local closure of a range -/

/-- If `a ≫ b = 0`, then `b` kills every value of `a`. -/
lemma val_app_apply_eq_zero {A B D : _root_.SheafOfModules.{v} R} (a : A ⟶ B) (b : B ⟶ D)
    (h : a ≫ b = 0) (X : Cᵒᵖ) (x : A.val.obj X) : b.val.app X (a.val.app X x) = 0 := by
  change (a ≫ b).val.app X x = 0
  rw [h]
  rfl

/-- A section of a sheaf of modules that restricts to zero along every arrow of a covering sieve is
zero. -/
theorem eq_zero_of_locally_eq_zero {M : _root_.SheafOfModules.{v} R} {X : Cᵒᵖ}
    (s : M.val.obj X) {S : Sieve X.unop} (hS : S ∈ J X.unop)
    (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X.unop), S g → M.val.map g.op s = 0) : s = 0 := by
  refine (isSheaf_forgetPresheaf M S hS).isSeparatedFor.ext (t₁ := s) (t₂ := 0)
    fun Y g hg => ?_
  change M.val.map g.op s = M.val.map g.op 0
  rw [h g hg, map_zero]

/-- A morphism out of `G` that kills `f : F ⟶ G` kills the local closure of the range of `f`. -/
theorem app_eq_zero_of_mem_localClosure {F G Z : _root_.SheafOfModules.{v} R} (f : F ⟶ G)
    (k : G ⟶ Z) (hk : f ≫ k = 0) {X : Cᵒᵖ} (x : G.val.obj X)
    (hx : x ∈ (localClosure G (presheafRangeSubmodule f.val)).obj X) :
    k.val.app X x = 0 := by
  refine eq_zero_of_locally_eq_zero _ hx (fun {Y} g hg => ?_)
  obtain ⟨m, hm⟩ := hg
  exact (PresheafOfModules.naturality_apply k.val g.op x).symm.trans
    (hm ▸ val_app_apply_eq_zero f k hk (op Y) m)

/-- The universe lift carries the local closure of the range of `f` into the local closure of the
range of the universe lift of `f`. -/
theorem mem_localClosure_moduleULift_map {F G : _root_.SheafOfModules.{v} R} (f : F ⟶ G)
    {X : Cᵒᵖ} (x : G.val.obj X)
    (hx : x ∈ (localClosure G (presheafRangeSubmodule f.val)).obj X) :
    (ULift.up x : ((moduleULift.{t, v} R).obj G).val.obj X) ∈
      (localClosure ((moduleULift.{t, v} R).obj G)
        (presheafRangeSubmodule ((moduleULift.{t, v} R).map f).val)).obj X := by
  refine J.superset_covering (fun Y g hg => ?_) hx
  obtain ⟨m, hm⟩ := hg
  exact ⟨ULift.up m, congrArg ULift.up hm⟩

/-! ### The sectionwise kernel as a submodule of the source sheaf -/

/-- The sectionwise kernel of a morphism of presheaves of modules, as a submodule of the source. -/
noncomputable def presheafKerSubmodule {M N : PresheafOfModules.{v} R.obj} (f : M ⟶ N) :
    M.Submodule where
  obj X := LinearMap.ker (f.app X).hom
  map {X Y} g := by
    intro x hx
    change f.app Y (M.map g x) = 0
    exact (PresheafOfModules.naturality_apply f g x).trans
      (congrArg (N.map g) hx |>.trans (map_zero (N.map g).hom))

/-- The sectionwise kernel of a morphism of sheaves of modules, as a submodule of the source
sheaf. -/
noncomputable def kerSubmodule {M N : _root_.SheafOfModules.{v} R} (φ : M ⟶ N) : M.Submodule where
  toSubmodule := presheafKerSubmodule φ.val
  isSheaf {X} s hs :=
    eq_zero_of_locally_eq_zero (φ.val.app X s) hs
      (fun {_Y} g hg => (PresheafOfModules.naturality_apply φ.val g.op s).symm.trans hg)

/-- The inclusion of `kerSubmodule φ` followed by `φ` is zero. -/
lemma kerSubmodule_ι_comp {M N : _root_.SheafOfModules.{v} R} (φ : M ⟶ N) :
    (kerSubmodule φ).ι ≫ φ = 0 := by
  refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun X => ?_))
  ext x
  exact x.2

/-- The inclusion of `kerSubmodule φ` is a kernel of `φ`. -/
noncomputable def isLimitKernelForkKerSubmodule {M N : _root_.SheafOfModules.{v} R} (φ : M ⟶ N) :
    IsLimit (KernelFork.ofι (kerSubmodule φ).ι (kerSubmodule_ι_comp φ)) :=
  KernelFork.IsLimit.ofι' _ _ (fun {_A} a ha =>
    ⟨sheafFactorThruSubmodule a (kerSubmodule φ)
      (fun X m => val_app_apply_eq_zero a φ ha X m),
      sheafFactorThruSubmodule_ι a _ _⟩)

/-- Let `a ≫ φ = 0` with `kernel.lift φ a` an epimorphism, and suppose epimorphisms of
`SheafOfModules.{v} R` are locally surjective. Then every section killed by `φ` lies in the local
closure of the range of `a`. -/
theorem mem_localClosure_of_epi_kernelLift {A M N : _root_.SheafOfModules.{v} R}
    (a : A ⟶ M) (φ : M ⟶ N) (ha : a ≫ φ = 0) (hlift : Epi (kernel.lift φ a ha))
    (hepi : ∀ {P Q : _root_.SheafOfModules.{v} R} (ψ : P ⟶ Q), Epi ψ →
      Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map ψ.val))
    (X : Cᵒᵖ) (x : M.val.obj X) (hx : φ.val.app X x = 0) :
    x ∈ (localClosure M (presheafRangeSubmodule a.val)).obj X := by
  set k := sheafFactorThruSubmodule a (kerSubmodule φ)
    (fun X m => val_app_apply_eq_zero a φ ha X m)
  have hk : k ≫ (kerSubmodule φ).ι = a := sheafFactorThruSubmodule_ι a _ _
  have he : Epi k := by
    have hcomp : (IsLimit.conePointUniqueUpToIso (kernelIsKernel φ)
        (isLimitKernelForkKerSubmodule φ)).hom ≫ (kerSubmodule φ).ι = kernel.ι φ := by
      simpa using IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel φ)
        (isLimitKernelForkKerSubmodule φ) WalkingParallelPair.zero
    have h2 : kernel.lift φ a ha ≫ (IsLimit.conePointUniqueUpToIso (kernelIsKernel φ)
        (isLimitKernelForkKerSubmodule φ)).hom = k := by
      rw [← cancel_mono (kerSubmodule φ).ι, Category.assoc, hcomp, kernel.lift_ι, hk]
    rw [← h2]
    exact epi_comp _ _
  have := hepi k he
  refine J.superset_covering (fun Y g hg => ?_)
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R.obj).map k.val)
      (U := X) (⟨x, hx⟩ : (kerSubmodule φ).obj X))
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, ?_⟩
  have h : (k ≫ (kerSubmodule φ).ι).val.app (op Y) m = M.val.map g.op x :=
    congrArg (fun z => (kerSubmodule φ).ι.val.app (op Y) z) hm
  rwa [hk] at h

/-! ### Transfer of a cokernel along the universe lift -/

section CokernelTransfer

variable [HasSheafify J AddCommGrpCat.{max v t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v t}]

/-- Let `π : G ⟶ Q` be locally surjective and kill `f`, and assume that every section of `G` killed
by `π` lies in the local closure of the range of `f`. Then the universe lift of `π` is a cokernel
of the universe lift of `f`. -/
noncomputable def isColimitCokernelCoforkMapModuleULift
    {F G Q : _root_.SheafOfModules.{v} R} (f : F ⟶ G) (π : G ⟶ Q) (w : f ≫ π = 0)
    (hπ : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map π.val))
    (hker : ∀ (X : Cᵒᵖ) (x : G.val.obj X), π.val.app X x = 0 →
      x ∈ (localClosure G (presheafRangeSubmodule f.val)).obj X) :
    IsColimit (CokernelCofork.ofπ ((moduleULift.{t, v} R).map π)
      (show (moduleULift.{t, v} R).map f ≫ (moduleULift.{t, v} R).map π = 0 by
        rw [← Functor.map_comp, w, Functor.map_zero])) := by
  haveI hepi : Epi ((moduleULift.{t, v} R).map π) :=
    EpiMono.epi_of_isLocallySurjective _ (isLocallySurjective_moduleULift_map π hπ)
  refine CokernelCofork.IsColimit.ofπ' _ _ (fun {A} k hk => ?_)
  have hkill : ∀ (X : Cᵒᵖ) (y : ((moduleULift.{t, v} R).obj G).val.obj X),
      ((moduleULift.{t, v} R).map π).val.app X y = 0 → k.val.app X y = 0 := fun X y hy =>
    app_eq_zero_of_mem_localClosure ((moduleULift.{t, v} R).map f) k hk y
      (mem_localClosure_moduleULift_map f y.down (hker X y.down (congrArg ULift.down hy)))
  have hz : kernel.ι ((moduleULift.{t, v} R).map π) ≫ k = 0 := by
    refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun X => ?_))
    ext z
    exact hkill X _ (val_app_apply_eq_zero _ _
      (kernel.condition ((moduleULift.{t, v} R).map π)) X z)
  exact ⟨Abelian.epiDesc _ k hz, Abelian.comp_epiDesc _ k hz⟩

end CokernelTransfer

end LocalClosure

end DCAG.SheafOfModules

end
