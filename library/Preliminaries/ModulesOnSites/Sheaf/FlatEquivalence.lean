/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Vanishing
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# Relations between sections of a flat sheaf of modules, in an arbitrary universe

Let `F` be a sheaf of modules on a ringed site. The universe of its sections is independent of the
site.

## Main results

* `DCAG.SheafOfModules.hasLocalSingleRelationFactorizations_of_isFlat_freeUniverse`: if `F` is flat,
  then every relation `∑ᵢ aᵢ • sᵢ = 0` between sections of `F` factors locally through a finite free
  module.

## Implementation notes

The relation is tested on the free presheaf of modules on `n`-tuples of sections of the structure
sheaf, and on its subpresheaf that the universal relation generates.

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 04VX](https://stacks.math.columbia.edu/tag/04VX)

Tags covered: 08FC (part (1) implies part (2)).
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry.SheafOfModules (IsFlat)

universe w v u

namespace DCAG.SheafOfModules

section TensorAlgebra

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Tensoring a split injection with a fixed module gives an injection. -/
lemma injective_rTensor_of_retraction (f : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hr : ∀ x, r (f x) = x) :
    Function.Injective (LinearMap.rTensor P f) := by
  intro x y hxy
  have h := congrArg (LinearMap.rTensor P r) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at h
  rw [show r ∘ₗ f = LinearMap.id from LinearMap.ext hr, LinearMap.rTensor_id] at h
  simpa using h

/-- If a combination `∑ᵢ rᵢ • nᵢ` vanishes, then so does `∑ᵢ (rᵢ • m) ⊗ nᵢ` for every `m`: the
scalars can be moved across the tensor sign and collected. -/
lemma sum_smul_tmul_eq_zero {ι : Type*} [Fintype ι] (r : ι → R) (m : M) (n : ι → N)
    (h : ∑ i, r i • n i = 0) :
    ∑ i, (r i • m) ⊗ₜ[R] n i = 0 := by
  have e : ∑ i, (r i • m) ⊗ₜ[R] n i = m ⊗ₜ[R] ∑ i, r i • n i := by
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [e, h, TensorProduct.tmul_zero]

/-- Let `m` generate the submodule `S`, let `ψ` map `S` to the span of `m` and fix `m`, and let `∑ᵢ
mᵢ ⊗ sᵢ` vanish in `S ⊗ F`. Then `s` factors through a finite free module by a matrix that
annihilates the values of any functional `c` at the `mᵢ`. -/
private theorem exists_factorization_of_retraction {A F : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup F] [Module R F] {n : ℕ} (S : Submodule R A) (m : Fin n → A)
    (hm : ∀ i, m i ∈ S) (ψ : A →ₗ[R] A) (c : A →ₗ[R] R) (d : Fin n → R)
    (hfix : ∀ i, ψ (m i) = m i) (hψ : ∀ y ∈ S, ψ y ∈ Submodule.span R (Set.range m))
    (hc : ∀ i, c (m i) = d i) (s : Fin n → F)
    (h : ∑ i, (⟨m i, hm i⟩ : S) ⊗ₜ[R] s i = 0) :
    ∃ (l : ℕ) (t : Fin l → F) (B : Fin l → Fin n → R),
      (∀ i, s i = ∑ k, B k i • t k) ∧ (∀ k, ∑ i, B k i * d i = 0) := by
  set Qv := Submodule.span R (Set.range fun i ↦ (⟨m i, hm i⟩ : S)) with hQv
  have hψ₀ : ∀ y : S, ψ y ∈ S := fun y ↦
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hm i) (hψ y y.2)
  set ψ' : S →ₗ[R] S := LinearMap.codRestrict S (ψ ∘ₗ S.subtype) hψ₀ with hψ'
  have hψQ : ∀ y : S, ψ' y ∈ Qv := fun y ↦ by
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hψ y y.2)
    have : ψ' y = ∑ i, e i • (⟨m i, hm i⟩ : S) := Subtype.ext <| by
      simp only [Submodule.coe_sum, Submodule.coe_smul]; exact he.symm
    exact this ▸ sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hρ : ∀ q : Qv, (LinearMap.codRestrict Qv ψ' hψQ) (Qv.subtype q) = q := fun q ↦ by
    refine Subtype.ext ?_
    have : ∀ y ∈ Qv, ψ' y = y := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact Subtype.ext (hfix i)
      | zero => exact map_zero _
      | add z z' hz hz' ihz ihz' => rw [map_add, ihz, ihz']
      | smul r z hz ih => rw [map_smul, ih]
    exact this q.1 q.2
  obtain ⟨l, B, t, h1, h2⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
      (injective_rTensor_of_retraction Qv.subtype (LinearMap.codRestrict Qv ψ' hψQ) hρ) h
  refine ⟨l, t, fun k i ↦ B i k, h1, fun k ↦ ?_⟩
  have h3 := congrArg (c ∘ₗ S.subtype) (h2 k)
  simpa [hc] using h3

end TensorAlgebra

section CommSq

/-- The image of a commuting square under two successive functors is a commuting square. -/
lemma functor_map_square {D E K : Type*} [Category D] [Category E] [Category K]
    (T : D ⥤ E) (S : E ⥤ K) {P Q P' Q' : D} {u : P ⟶ Q} {ηP : P ⟶ P'} {ηQ : Q ⟶ Q'}
    {w : P' ⟶ Q'} (sq : u ≫ ηQ = ηP ≫ w) :
    S.map (T.map u) ≫ S.map (T.map ηQ) = S.map (T.map ηP) ≫ S.map (T.map w) := by
  rw [← S.map_comp, ← T.map_comp, sq, T.map_comp, S.map_comp]

/-- In a commuting square whose left and bottom edges are monomorphisms, the top edge is a
monomorphism. -/
lemma mono_of_square {K : Type*} [Category K] {A B A' B' : K} {f : A ⟶ B} {g : A ⟶ A'}
    {h : B ⟶ B'} {k : A' ⟶ B'} (sq : f ≫ h = g ≫ k) (hg : Mono g) (hk : Mono k) : Mono f := by
  have := hg
  have := hk
  exact mono_of_mono_fac sq

end CommSq

section Construction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The presheaf `Hom(-, U)`, lifted to the universe of the structure sheaf. -/
@[simps]
def uliftYoneda (U : C) : Cᵒᵖ ⥤ Type (max v w) where
  obj X := ULift.{w} (X.unop ⟶ U)
  map {X Y} h := ↾fun (x : ULift.{w} (X.unop ⟶ U)) ↦ (ULift.up (h.unop ≫ x.down) :
    ULift.{w} (Y.unop ⟶ U))

variable (O : Sheaf J CommRingCat.{max v w})

/-- The free presheaf of `O`-modules on `Hom(-, U)`. -/
noncomputable abbrev freeOn (U : C) :
    PresheafOfModules.{max v w} (ringPresheaf O.obj) :=
  PresheafOfModules.freeObj (R := ringPresheaf O.obj) (uliftYoneda.{w} U)

variable {O}

/-- The section of `freeOn O U` over `X` supported in the component indexed by `g : X ⟶ U`,
with coefficient the restriction of `a i` along `g`. -/
noncomputable def relGen {U : C} {n : ℕ}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (g : X.unop ⟶ U) (i : Fin n) : (freeOn O U).obj X :=
  ((ringPresheaf O.obj).map g.op).hom (a i) •
    (ModuleCat.freeMk (ULift.up g : (uliftYoneda.{w} U).obj X) : (freeOn O U).obj X)

/-- `relGen a X g i` is the finitely supported function at `g` with value the restriction of
`a i` along `g`. -/
lemma relGen_eq_single {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (g : X.unop ⟶ U) (i : Fin n) :
    relGen a X g i = Finsupp.single (ULift.up g : (uliftYoneda.{w} U).obj X)
      (((ringPresheaf O.obj).map g.op).hom (a i)) :=
  (Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))

/-- Restricting along `h` the basis element of `freeOn O U` indexed by `g` gives the basis
element indexed by `h.unop ≫ g`. -/
lemma freeOn_map_freeMk {U : C} {X Y : Cᵒᵖ} (h : X ⟶ Y) (g : X.unop ⟶ U) :
    (freeOn O U).map h
        (ModuleCat.freeMk (ULift.up g : (uliftYoneda.{w} U).obj X) : (freeOn O U).obj X) =
      (ModuleCat.freeMk (ULift.up (h.unop ≫ g) : (uliftYoneda.{w} U).obj Y) :
        (freeOn O U).obj Y) := by
  rw [PresheafOfModules.freeObj_map]
  exact ModuleCat.freeDesc_apply _ _

/-- Restricting `relGen a X g i` along `h` gives `relGen a Y (h.unop ≫ g) i`. -/
lemma freeOn_map_relGen {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {X Y : Cᵒᵖ} (h : X ⟶ Y) (g : X.unop ⟶ U) (i : Fin n) :
    (freeOn O U).map h (relGen a X g i) = relGen a Y (h.unop ≫ g) i := by
  have hc : ((ringPresheaf O.obj).map h).hom (((ringPresheaf O.obj).map g.op).hom (a i))
      = ((ringPresheaf O.obj).map (h.unop ≫ g).op).hom (a i) := by
    simp
  refine (PresheafOfModules.map_smul _ h _ _).trans ?_
  exact congrArg₂ (fun (r : (ringPresheaf O.obj).obj Y) (z : (freeOn O U).obj Y) ↦ r • z) hc
    (freeOn_map_freeMk ..)

/-- The subpresheaf of `freeOn O U` which, over `X`, is generated in the component indexed by
`g : X ⟶ U` by the restrictions of `a` along `g`. -/
noncomputable def relSubmodule {U : C} {n : ℕ}
    (a : Fin n → (ringPresheaf O.obj).obj (op U)) : (freeOn O U).Submodule where
  obj X := Submodule.span ((ringPresheaf O.obj).obj X)
    (Set.range fun p : (X.unop ⟶ U) × Fin n ↦ relGen a X p.1 p.2)
  map {X Y} f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    refine Submodule.mem_comap.mpr ?_
    change (freeOn O U).map f (relGen a X p.1 p.2) ∈ _
    rw [freeOn_map_relGen]
    exact Submodule.subset_span ⟨(f.unop ≫ p.1, p.2), rfl⟩

/-- Each `relGen a X g i` is a section of `relSubmodule a` over `X`. -/
lemma relGen_mem {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (g : X.unop ⟶ U) (i : Fin n) :
    relGen a X g i ∈ (relSubmodule a).obj X :=
  Submodule.subset_span ⟨(g, i), rfl⟩

/-- Over `U` itself, the generator attached to the identity arrow is `a i` times the basis
element indexed by the identity. -/
lemma relGen_id {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U)) (i : Fin n) :
    relGen a (op U) (𝟙 U) i
      = a i • (ModuleCat.freeMk (ULift.up (𝟙 U) : (uliftYoneda.{w} U).obj (op U)) :
          (freeOn O U).obj (op U)) := by
  rw [relGen]
  congr 1
  simp

end Construction

section LocalStep

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{max v w}}

/-- The coefficient of a section of `freeOn O U` in the component indexed by `f : X ⟶ U`. -/
noncomputable def relCoeff {U : C} (X : Cᵒᵖ) (f : X.unop ⟶ U) :
    (freeOn O U).obj X →ₗ[(ringPresheaf O.obj).obj X] (ringPresheaf O.obj).obj X :=
  show ((uliftYoneda.{w} U).obj X →₀ (ringPresheaf O.obj).obj X) →ₗ[_] _ from
    Finsupp.lapply (ULift.up f)

/-- Projection of `freeOn O U` onto the component indexed by a fixed `f : X ⟶ U`. -/
noncomputable def relProj {U : C} (X : Cᵒᵖ) (f : X.unop ⟶ U) :
    (freeOn O U).obj X →ₗ[(ringPresheaf O.obj).obj X] (freeOn O U).obj X :=
  show ((uliftYoneda.{w} U).obj X →₀ (ringPresheaf O.obj).obj X) →ₗ[_]
      ((uliftYoneda.{w} U).obj X →₀ (ringPresheaf O.obj).obj X) from
    (Finsupp.lsingle (ULift.up f)).comp (Finsupp.lapply (ULift.up f))

/-- The `f`-coefficient of `relGen a X f i` is the restriction of `a i` along `f`. -/
lemma relCoeff_relGen_self {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (f : X.unop ⟶ U) (i : Fin n) :
    relCoeff X f (relGen a X f i) = ((ringPresheaf O.obj).map f.op).hom (a i) := by
  rw [relGen_eq_single]
  exact Finsupp.single_eq_same

/-- The projection onto the `f`-component fixes `relGen a X f i`. -/
lemma relProj_relGen_self {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (f : X.unop ⟶ U) (i : Fin n) :
    relProj X f (relGen a X f i) = relGen a X f i := by
  rw [relGen_eq_single]
  exact congrArg (Finsupp.single (ULift.up f : (uliftYoneda.{w} U).obj X))
    Finsupp.single_eq_same

/-- The projection onto the `f`-component kills `relGen a X g i` for `g ≠ f`. -/
lemma relProj_relGen_of_ne {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (f g : X.unop ⟶ U) (i : Fin n) (hgf : g ≠ f) :
    relProj X f (relGen a X g i) = 0 := by
  have h0 : (Finsupp.single (ULift.up g : (uliftYoneda.{w} U).obj X)
        (((ringPresheaf O.obj).map g.op).hom (a i)))
      (ULift.up f : (uliftYoneda.{w} U).obj X) = 0 :=
    Finsupp.single_eq_of_ne (fun hc ↦ hgf (congrArg ULift.down hc).symm)
  exact (congrArg (relProj X f) (relGen_eq_single a X g i)).trans
    ((congrArg (Finsupp.single (ULift.up f : (uliftYoneda.{w} U).obj X)) h0).trans
      (Finsupp.single_zero _))

/-- The projection onto the `f`-component maps the sections of `relSubmodule a` into the
submodule generated by the `f`-component generators. -/
lemma relProj_mem_span {U : C} {n : ℕ} (a : Fin n → (ringPresheaf O.obj).obj (op U))
    (X : Cᵒᵖ) (f : X.unop ⟶ U) {x : (freeOn O U).obj X} (hx : x ∈ (relSubmodule a).obj X) :
    relProj X f x ∈ Submodule.span ((ringPresheaf O.obj).obj X)
      (Set.range fun i : Fin n ↦ relGen a X f i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    by_cases hp : p.1 = f
    · subst hp
      rw [relProj_relGen_self]
      exact Submodule.subset_span ⟨p.2, rfl⟩
    · rw [relProj_relGen_of_ne a X f p.1 p.2 hp]
      exact zero_mem _
  | zero => simp
  | add y z hy hz ihy ihz =>
    rw [map_add]
    exact add_mem ihy ihz
  | smul r y hy ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

/-- If the element of the relation vanishes in `relSubmodule a ⊗ F` over `X`, then `s` factors
through a finite free module by a matrix that annihilates the relation. -/
lemma exists_relFactorization {U : C} {n : ℕ}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{max v w} (ringPresheaf O.obj)}
    (X : Cᵒᵖ) (f : X.unop ⟶ U) (s : Fin n → F.obj X)
    (h : ∑ i, (⟨relGen a X f i, relGen_mem a X f i⟩ :
        ((relSubmodule a).toPresheafOfModules).obj X) ⊗ₜ[(ringPresheaf O.obj).obj X] s i = 0) :
    ∃ (l : ℕ) (t : Fin l → F.obj X) (B : Fin l → Fin n → (ringPresheaf O.obj).obj X),
      (∀ i, s i = ∑ k, B k i • t k) ∧
      (∀ k, ∑ i, B k i * ((ringPresheaf O.obj).map f.op).hom (a i) = 0) := by
  exact exists_factorization_of_retraction ((relSubmodule a).obj X) (fun i ↦ relGen a X f i)
    (relGen_mem a X f · ·) (relProj X f) (relCoeff X f) _ (relProj_relGen_self a X f)
    (fun _ hy ↦ relProj_mem_span a X f hy) (relCoeff_relGen_self a X f) s h

/-- Let `ι : P ⟶ Q` be locally injective after the tensor product with `F`. Then an element of `P ⊗
F` that `ι` kills vanishes locally, and what follows from its vanishing holds on a covering sieve.
-/
private theorem exists_sieve_of_isLocallyInjective {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {P Q F : PresheafOfModules.{w} (ringPresheaf R)} (ι : P ⟶ Q)
    (hu : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf R)).map ((presheafTensorRight F).map ι)))
    {U : C} (z : (presheafTensorObj P F).obj (op U))
      (hz : ((presheafTensorRight F).map ι).app (op U) z = 0)
    (T : ∀ ⦃V : C⦄, (V ⟶ U) → Prop)
    (hT : ∀ ⦃V : C⦄ (f : V ⟶ U), (presheafTensorObj P F).map f.op z = 0 → T f) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (f : V ⟶ U), S f → T f :=
  ⟨Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (ringPresheaf R)).obj (presheafTensorObj P F)) (X := op U)
        z 0,
    Presheaf.equalizerSieve_mem J
      ((PresheafOfModules.toPresheaf (ringPresheaf R)).map ((presheafTensorRight F).map ι)) z 0
      (hz.trans (map_zero _).symm),
    fun _ f hf ↦ hT f (hf.trans (map_zero _))⟩

end LocalStep

section TupleConstruction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The presheaf of `n`-tuples of sections of the structure sheaf. -/
@[simps]
def coeffTuples (O : Sheaf J CommRingCat.{w}) (n : ℕ) : Cᵒᵖ ⥤ Type w where
  obj X := Fin n → (ringPresheaf O.obj).obj X
  map {X Y} h := ↾fun (b : Fin n → (ringPresheaf O.obj).obj X) ↦
    (fun i ↦ ((ringPresheaf O.obj).map h).hom (b i) : Fin n → (ringPresheaf O.obj).obj Y)

/-- The free presheaf of `O`-modules on the `n`-tuples of sections of the structure sheaf. -/
noncomputable abbrev freeTuples (O : Sheaf J CommRingCat.{w}) (n : ℕ) :
    PresheafOfModules.{w} (ringPresheaf O.obj) :=
  PresheafOfModules.freeObj (R := ringPresheaf O.obj) (coeffTuples O n)

variable {O : Sheaf J CommRingCat.{w}}

/-- The section of `freeTuples O n` over `X` attached to a tuple `b` of sections and an index
`i`: the basis element indexed by `b`, scaled by the `i`-th entry of `b`. -/
noncomputable def tupleGen {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X)
    (i : Fin n) : (freeTuples O n).obj X :=
  b i • (ModuleCat.freeMk (b : (coeffTuples O n).obj X) : (freeTuples O n).obj X)

/-- `tupleGen X b i` is the finitely supported function at `b` with value `b i`. -/
lemma tupleGen_eq_single {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X) (i : Fin n) :
    tupleGen X b i = Finsupp.single (b : (coeffTuples O n).obj X) (b i) :=
  (Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))

/-- Restricting along `h` the basis element of `freeTuples O n` indexed by `b` gives the basis
element indexed by the restriction of `b`. -/
lemma freeTuples_map_freeMk {n : ℕ} {X Y : Cᵒᵖ} (h : X ⟶ Y) (b : (coeffTuples O n).obj X) :
    (freeTuples O n).map h (ModuleCat.freeMk b : (freeTuples O n).obj X) =
      (ModuleCat.freeMk ((coeffTuples O n).map h b) : (freeTuples O n).obj Y) := by
  rw [PresheafOfModules.freeObj_map]
  exact ModuleCat.freeDesc_apply _ _

/-- Restricting `tupleGen X b i` along `h` gives the generator attached to the restriction of
`b` and the same index `i`. -/
lemma freeTuples_map_tupleGen {n : ℕ} {X Y : Cᵒᵖ} (h : X ⟶ Y)
    (b : Fin n → (ringPresheaf O.obj).obj X) (i : Fin n) :
    (freeTuples O n).map h (tupleGen X b i)
      = tupleGen Y (fun j ↦ ((ringPresheaf O.obj).map h).hom (b j)) i :=
  (PresheafOfModules.map_smul _ h _ _).trans
    (congrArg (fun z : (freeTuples O n).obj Y ↦ ((ringPresheaf O.obj).map h).hom (b i) • z)
      (freeTuples_map_freeMk h (b : (coeffTuples O n).obj X)))

/-- The subpresheaf of `freeTuples O n` which, over `X`, is generated by the sections
`tupleGen X b i` for every tuple `b` of sections over `X` and every index `i`. -/
noncomputable def tupleSubmodule (O : Sheaf J CommRingCat.{w}) (n : ℕ) :
    (freeTuples O n).Submodule where
  obj X := Submodule.span ((ringPresheaf O.obj).obj X)
    (Set.range fun p : (Fin n → (ringPresheaf O.obj).obj X) × Fin n ↦ tupleGen X p.1 p.2)
  map {X Y} h := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    refine Submodule.mem_comap.mpr ?_
    change (freeTuples O n).map h (tupleGen X p.1 p.2) ∈ _
    rw [freeTuples_map_tupleGen]
    exact Submodule.subset_span ⟨(fun j ↦ ((ringPresheaf O.obj).map h).hom (p.1 j), p.2), rfl⟩

/-- Each `tupleGen X b i` is a section of `tupleSubmodule O n` over `X`. -/
lemma tupleGen_mem {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X) (i : Fin n) :
    tupleGen X b i ∈ (tupleSubmodule O n).obj X :=
  Submodule.subset_span ⟨(b, i), rfl⟩

/-- Restricting the generator attached to `b` along `f` gives the generator attached to the
restriction of `b`, as a section of `tupleSubmodule O n`. -/
lemma tupleSubmodule_map_tupleGen {n : ℕ} {X Y : Cᵒᵖ} (h : X ⟶ Y)
    (b : Fin n → (ringPresheaf O.obj).obj X) (i : Fin n) :
    ((tupleSubmodule O n).toPresheafOfModules).map h
        (⟨tupleGen X b i, tupleGen_mem X b i⟩ :
          ((tupleSubmodule O n).toPresheafOfModules).obj X)
      = (⟨tupleGen Y (fun j ↦ ((ringPresheaf O.obj).map h).hom (b j)) i,
          tupleGen_mem Y _ i⟩ : ((tupleSubmodule O n).toPresheafOfModules).obj Y) :=
  Subtype.ext (freeTuples_map_tupleGen h b i)

end TupleConstruction

section TupleLocalStep

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}

/-- The coefficient of a section of `freeTuples O n` in the component indexed by the tuple
`b`. -/
noncomputable def tupleCoeff {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X) :
    (freeTuples O n).obj X →ₗ[(ringPresheaf O.obj).obj X] (ringPresheaf O.obj).obj X :=
  show ((coeffTuples O n).obj X →₀ (ringPresheaf O.obj).obj X) →ₗ[_] _ from
    Finsupp.lapply (b : (coeffTuples O n).obj X)

/-- Projection of `freeTuples O n` onto the component indexed by the tuple `b`. -/
noncomputable def tupleProj {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X) :
    (freeTuples O n).obj X →ₗ[(ringPresheaf O.obj).obj X] (freeTuples O n).obj X :=
  show ((coeffTuples O n).obj X →₀ (ringPresheaf O.obj).obj X) →ₗ[_]
      ((coeffTuples O n).obj X →₀ (ringPresheaf O.obj).obj X) from
    (Finsupp.lsingle (b : (coeffTuples O n).obj X)).comp
      (Finsupp.lapply (b : (coeffTuples O n).obj X))

/-- The `b`-coefficient of `tupleGen X b i` is `b i`. -/
lemma tupleCoeff_tupleGen_self {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X)
    (i : Fin n) : tupleCoeff X b (tupleGen X b i) = b i := by
  rw [tupleGen_eq_single]
  exact Finsupp.single_eq_same

/-- The projection onto the `b`-component fixes `tupleGen X b i`. -/
lemma tupleProj_tupleGen_self {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X)
    (i : Fin n) : tupleProj X b (tupleGen X b i) = tupleGen X b i := by
  rw [tupleGen_eq_single]
  exact congrArg (Finsupp.single (b : (coeffTuples O n).obj X)) Finsupp.single_eq_same

/-- The projection onto the `b`-component kills `tupleGen X c i` for `c ≠ b`. -/
lemma tupleProj_tupleGen_of_ne {n : ℕ} (X : Cᵒᵖ)
    (b c : Fin n → (ringPresheaf O.obj).obj X) (i : Fin n) (hcb : c ≠ b) :
    tupleProj X b (tupleGen X c i) = 0 := by
  have h0 : (Finsupp.single (c : (coeffTuples O n).obj X) (c i))
      (b : (coeffTuples O n).obj X) = 0 :=
    Finsupp.single_eq_of_ne (Ne.symm hcb)
  exact (congrArg (tupleProj X b) (tupleGen_eq_single X c i)).trans
    ((congrArg (Finsupp.single (b : (coeffTuples O n).obj X)) h0).trans (Finsupp.single_zero _))

/-- The projection onto the `b`-component maps the sections of `tupleSubmodule O n` into the
submodule generated by the `b`-component generators. -/
lemma tupleProj_mem_span {n : ℕ} (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X)
    {x : (freeTuples O n).obj X} (hx : x ∈ (tupleSubmodule O n).obj X) :
    tupleProj X b x ∈ Submodule.span ((ringPresheaf O.obj).obj X)
      (Set.range fun i : Fin n ↦ tupleGen X b i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    by_cases hp : p.1 = b
    · subst hp
      rw [tupleProj_tupleGen_self]
      exact Submodule.subset_span ⟨p.2, rfl⟩
    · rw [tupleProj_tupleGen_of_ne X b p.1 p.2 hp]
      exact zero_mem _
  | zero => simp
  | add y z hy hz ihy ihz =>
    rw [map_add]
    exact add_mem ihy ihz
  | smul r y hy ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

/-- If the element of the relation of the tuple `b` vanishes in `tupleSubmodule O n ⊗ F` over `X`,
then `s` factors through a finite free module by a matrix that annihilates `b`. -/
lemma exists_tupleFactorization {n : ℕ} {F : PresheafOfModules.{w} (ringPresheaf O.obj)}
    (X : Cᵒᵖ) (b : Fin n → (ringPresheaf O.obj).obj X) (s : Fin n → F.obj X)
    (h : ∑ i, (⟨tupleGen X b i, tupleGen_mem X b i⟩ :
        ((tupleSubmodule O n).toPresheafOfModules).obj X) ⊗ₜ[(ringPresheaf O.obj).obj X] s i = 0) :
    ∃ (l : ℕ) (t : Fin l → F.obj X) (B : Fin l → Fin n → (ringPresheaf O.obj).obj X),
      (∀ i, s i = ∑ k, B k i • t k) ∧ (∀ k, ∑ i, B k i * b i = 0) := by
  exact exists_factorization_of_retraction ((tupleSubmodule O n).obj X) (tupleGen X b)
    (tupleGen_mem X b) (tupleProj X b) (tupleCoeff X b) b (tupleProj_tupleGen_self X b)
    (fun _ hy ↦ tupleProj_mem_span X b hy) (tupleCoeff_tupleGen_self X b) s h

/-- If `∑ᵢ aᵢ • sᵢ = 0`, then the image of `∑ᵢ gᵢ ⊗ sᵢ` in `freeTuples O n ⊗ F` vanishes, for the
generators `gᵢ` of `tupleSubmodule O n` of the tuple `a`. -/
lemma tensorRight_map_tupleIota_app_eq_zero {n : ℕ} {U : C}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{w} (ringPresheaf O.obj)} (s : Fin n → F.obj (op U))
    (h : ∑ i, a i • s i = 0) :
    ((presheafTensorRight F).map (tupleSubmodule O n).ι).app (op U)
        (∑ i, (⟨tupleGen (op U) a i, tupleGen_mem (op U) a i⟩ :
          ((tupleSubmodule O n).toPresheafOfModules).obj (op U))
          ⊗ₜ[(ringPresheaf O.obj).obj (op U)] s i) = 0 := by
  refine (map_sum _ _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (sum_smul_tmul_eq_zero a
      (ModuleCat.freeMk (a : (coeffTuples O n).obj (op U)) : (freeTuples O n).obj (op U)) s h)
  exact tensorRight_map_app_tmul F (tupleSubmodule O n).ι (op U) _ (s i)

/-- Restriction of the relation element along `f : V ⟶ U` is the relation element attached to the
restricted tuple and the restricted sections. -/
lemma tensorObj_map_sum_tupleGen_tmul {n : ℕ} {U V : C}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{w} (ringPresheaf O.obj)} (s : Fin n → F.obj (op U)) (f : V ⟶ U) :
    (presheafTensorObj ((tupleSubmodule O n).toPresheafOfModules) F).map f.op
        (∑ i, (⟨tupleGen (op U) a i, tupleGen_mem (op U) a i⟩ :
          ((tupleSubmodule O n).toPresheafOfModules).obj (op U))
          ⊗ₜ[(ringPresheaf O.obj).obj (op U)] s i)
      = ∑ i, (⟨tupleGen (op V) (fun j ↦ ((ringPresheaf O.obj).map f.op).hom (a j)) i,
          tupleGen_mem (op V) _ i⟩ : ((tupleSubmodule O n).toPresheafOfModules).obj (op V))
          ⊗ₜ[(ringPresheaf O.obj).obj (op V)] F.map f.op (s i) := by
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (tensorObj_map_tmul ((tupleSubmodule O n).toPresheafOfModules) F f.op _ (s i)).trans ?_
  exact congrArg (fun z ↦ z ⊗ₜ[(ringPresheaf O.obj).obj (op V)] F.map f.op (s i))
    (tupleSubmodule_map_tupleGen f.op a i)

/-- If the inclusion of `tupleSubmodule O n` stays locally injective after the tensor product with
`F`, then every relation `∑ᵢ aᵢ • sᵢ = 0` factors locally through a finite free module. -/
lemma exists_covering_tupleFactorization {n : ℕ} {U : C}
    (a : Fin n → (ringPresheaf O.obj).obj (op U))
    {F : PresheafOfModules.{w} (ringPresheaf O.obj)} (s : Fin n → F.obj (op U))
    (h : ∑ i, a i • s i = 0)
    (hu : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map
        ((presheafTensorRight F).map (tupleSubmodule O n).ι))) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ (l : ℕ) (t : Fin l → F.obj (op V))
        (B : Fin l → Fin n → (ringPresheaf O.obj).obj (op V)),
        (∀ i, F.map f.op (s i) = ∑ k, B k i • t k) ∧
        (∀ k, ∑ i, B k i * ((ringPresheaf O.obj).map f.op).hom (a i) = 0) := by
  refine exists_sieve_of_isLocallyInjective _ hu _ (tensorRight_map_tupleIota_app_eq_zero a s h) _
    ?_
  intro V f hf
  exact exists_tupleFactorization (op V)
    (fun j ↦ ((ringPresheaf O.obj).map f.op).hom (a j)) (fun i ↦ F.map f.op (s i))
    ((tensorObj_map_sum_tupleGen_tmul a s f).symm.trans hf)

end TupleLocalStep

section Flat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

variable (O : Sheaf J CommRingCat.{w})

/-- Sheafification of presheaves of `O`-modules. -/
noncomputable abbrev shf := PresheafOfModules.sheafification (R := commRingSheafToRingSheaf O)
    (𝟙 (commRingSheafToRingSheaf O).obj)

/-- The right adjoint of `DCAG.SheafOfModules.shf`. -/
noncomputable abbrev shfRight := _root_.SheafOfModules.forget (commRingSheafToRingSheaf O) ⋙
  PresheafOfModules.restrictScalars (𝟙 (commRingSheafToRingSheaf O).obj)

/-- The sheafification adjunction for presheaves of `O`-modules. -/
noncomputable abbrev shfAdj : shf O ⊣ shfRight O :=
  PresheafOfModules.sheafificationAdjunction (R := commRingSheafToRingSheaf O)
    (𝟙 (commRingSheafToRingSheaf O).obj)

variable {O}

/-- The unit of the sheafification adjunction is locally injective. -/
instance isLocallyInjective_shfAdj_unit
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((shfAdj O).unit.app P)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))

/-- The unit of the sheafification adjunction is locally surjective. -/
instance isLocallySurjective_shfAdj_unit
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf _).map ((shfAdj O).unit.app P)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))

/-- Sections of a morphism of sheaves of modules which is a monomorphism are injective. -/
lemma isLocallyInjective_shfRight_map
    {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj} (u : P ⟶ Q)
    [Mono ((shf O).map u)] :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((shfRight O).map ((shf O).map u))) :=
  Presheaf.isLocallyInjective_of_injective _ _
    (fun X ↦ DCAG.SheafOfModules.injective_app_of_mono ((shf O).map u) X)

/-- Naturality of the unit of the sheafification adjunction. -/
lemma shfAdj_unit_naturality
    {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj} (u : P ⟶ Q) :
    u ≫ (shfAdj O).unit.app Q
      = (shfAdj O).unit.app P ≫ (shfRight O).map ((shf O).map u) :=
  (shfAdj O).unit.naturality u

/-- A morphism of presheaves of modules whose sheafification is a monomorphism is locally
injective. -/
lemma isLocallyInjective_of_mono_shf_map
    {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj} (u : P ⟶ Q)
    [Mono ((shf O).map u)] :
    Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map u) := by
  have h1 := isLocallyInjective_shfRight_map u
  rw [← Presheaf.isLocallyInjective_comp_iff J ((PresheafOfModules.toPresheaf _).map u)
    ((PresheafOfModules.toPresheaf _).map ((shfAdj O).unit.app Q)), ← Functor.map_comp,
    shfAdj_unit_naturality u, Functor.map_comp]
  infer_instance

/-- Tensoring presheaves of `O`-modules on the right by (the underlying presheaf of) a sheaf
of `O`-modules. -/
noncomputable abbrev tensorRightOf (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)) :=
  presheafTensorRight (O := O.obj) F.val

/-- The unit of sheafification is locally injective, for presheaves of modules over `ringPresheaf
O.obj`. -/
instance isLocallyInjective_shfAdj_unit_ringPresheaf
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map ((shfAdj O).unit.app P)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))

/-- The unit of sheafification is locally surjective, for presheaves of modules over `ringPresheaf
O.obj`. -/
instance isLocallySurjective_shfAdj_unit_ringPresheaf
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map ((shfAdj O).unit.app P)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The right adjoint of sheafification acts on morphisms by taking the underlying morphism of
presheaves of modules. -/
lemma shfRight_map_eq {M N : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)}
    (u : M ⟶ N) : (shfRight O).map u = u.val :=
  PresheafOfModules.hom_ext fun _ ↦ rfl

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The identity, read as the comparison morphism from `DCAG.ringPresheaf O.obj` to the underlying
presheaf of `DCAG.commRingSheafToRingSheaf O`, is locally injective. -/
instance isLocallyInjective_id_commRingSheafToRingSheaf :
    Presheaf.IsLocallyInjective J
      (show ringPresheaf O.obj ⟶ (commRingSheafToRingSheaf O).obj from
        𝟙 (commRingSheafToRingSheaf O).obj) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h ↦ h

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The companion of `DCAG.SheafOfModules.isLocallyInjective_id_commRingSheafToRingSheaf` for
local surjectivity. -/
instance isLocallySurjective_id_commRingSheafToRingSheaf :
    Presheaf.IsLocallySurjective J
      (show ringPresheaf O.obj ⟶ (commRingSheafToRingSheaf O).obj from
        𝟙 (commRingSheafToRingSheaf O).obj) :=
  Presheaf.isLocallySurjective_of_surjective _ _ fun _ x ↦ ⟨x, rfl⟩

/-- Sheafification preserves monomorphisms of presheaves of modules. -/
lemma mono_shf_map {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj}
    (u : P ⟶ Q) (hu : Mono u) : Mono ((shf O).map u) := by
  have := hu
  have h1 : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (commRingSheafToRingSheaf O).obj).map u) :=
    Presheaf.isLocallyInjective_of_injective _ _
      fun X ↦ PresheafOfModules.injective_of_mono u X
  have h2 : Sheaf.IsLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf (commRingSheafToRingSheaf O).obj).map u)) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J _).2 h1
  have h3 : Mono ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf (commRingSheafToRingSheaf O).obj).map u)) :=
    Sheaf.mono_of_isLocallyInjective _
  have h4 : Mono ((_root_.SheafOfModules.toSheaf (commRingSheafToRingSheaf O)).map
      ((shf O).map u)) := h3
  exact (_root_.SheafOfModules.toSheaf (commRingSheafToRingSheaf O)).mono_of_mono_map h4

/-- The morphism from a presheaf of modules to the presheaf of modules of its sheafification. -/
noncomputable def shfUnit (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    P ⟶ ((shf O).obj P).val :=
  (shfAdj O).unit.app P

/-- The morphism `shfUnit` is locally injective. -/
instance isLocallyInjective_shfUnit
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map (shfUnit P)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))

/-- The morphism `shfUnit` is locally surjective. -/
instance isLocallySurjective_shfUnit
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map (shfUnit P)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))

/-- Naturality of `DCAG.SheafOfModules.shfUnit`. -/
lemma shfUnit_naturality
    {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj} (u : P ⟶ Q) :
    u ≫ shfUnit Q = shfUnit P ≫ ((shf O).map u).val := by
  have h := shfAdj_unit_naturality u
  rwa [shfRight_map_eq] at h

/-- The naturality square of `DCAG.SheafOfModules.shfUnit` after tensoring with `F` and
sheafifying. -/
lemma square_shf_map_tensorRightOf_map
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))
    {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj} (u : P ⟶ Q) :
    (shf O).map ((tensorRightOf O F).map u) ≫
        (shf O).map ((tensorRightOf O F).map (shfUnit Q))
      = (shf O).map ((tensorRightOf O F).map (shfUnit P)) ≫
        (shf O).map ((tensorRightOf O F).map (((shf O).map u).val)) :=
  functor_map_square (D := PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj)
    (tensorRightOf O F) (shf O) (shfUnit_naturality u)

/-- Tensoring with `F` and sheafifying inverts the unit of the sheafification adjunction. -/
instance isIso_shf_map_tensorRightOf_map_shfUnit
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (P : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj) :
    IsIso ((shf O).map ((tensorRightOf O F).map (shfUnit P))) :=
  isIso_sheafification_map_tensorRight_map (O := O.obj) (R := commRingSheafToRingSheaf O)
    (N := F.val) (𝟙 (commRingSheafToRingSheaf O).obj) (shfUnit P)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The tensor product of a morphism of sheaves of modules `v` with `F` is a monomorphism if and
only if the sheafification of the tensor product of presheaves of modules is one. -/
private lemma mono_sheafTensor_flip_obj_map_iff
    (F : _root_.SheafOfModules.{w} (Tensor.ringSheaf O))
    {M N : _root_.SheafOfModules.{w} (Tensor.ringSheaf O)} (v : M ⟶ N) :
    Mono (((Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F).map v) ↔
      Mono ((Tensor.sheafification O).map
        (PresheafOfModules.tensorHom (O := O.obj) v.val (𝟙 F.val))) :=
  Iff.rfl

/-- For a flat `F`, tensoring with `F` and sheafifying preserves monomorphisms *of sheaves* of
modules. -/
lemma mono_shf_map_tensorRightOf_map_val
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} (hF : IsFlat F)
    {M N : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} (v : M ⟶ N) [Mono v] :
    Mono ((shf O).map ((tensorRightOf O F).map v.val)) := by
  have : Limits.PreservesFiniteLimits
      ((Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F) := hF.1
  have : ((Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F).PreservesMonomorphisms :=
    inferInstance
  have h := (mono_sheafTensor_flip_obj_map_iff F v).1
    (@Functor.map_mono _ _ _ _ ((Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F) this
      _ _ v ‹Mono v›)
  rw [Tensor.sheafification_def] at h
  exact h

/-- For a flat `F`, tensoring with `F` and sheafifying preserves monomorphisms *of presheaves* of
modules. -/
lemma mono_shf_map_tensorRightOf_map
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} (hF : IsFlat F)
    {P Q : PresheafOfModules.{w} (commRingSheafToRingSheaf O).obj} (u : P ⟶ Q)
    (hu : Mono u) :
    Mono ((shf O).map ((tensorRightOf O F).map u)) :=
  have := mono_shf_map u hu
  mono_of_square (square_shf_map_tensorRightOf_map F u) inferInstance
    (mono_shf_map_tensorRightOf_map_val hF ((shf O).map u))

/-- Every relation `∑ᵢ aᵢ • sᵢ = 0` between sections of a flat sheaf of modules factors locally
through a finite free module by a matrix that annihilates the relation. -/
@[stacks 08FC "part (1) implies part (2)", sga "4 V 8.2.11" "(a), special case"]
theorem hasLocalSingleRelationFactorizations_of_isFlat_freeUniverse
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} (hF : IsFlat F) :
    HasLocalSingleRelationFactorizations O F := by
  intro U n a s h
  have hmono : Mono (tupleSubmodule O n).ι := inferInstance
  have hloc : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O.obj)).map
        ((tensorRightOf O F).map (tupleSubmodule O n).ι)) :=
    have := mono_shf_map_tensorRightOf_map hF (tupleSubmodule O n).ι hmono
    isLocallyInjective_of_mono_shf_map ((tensorRightOf O F).map (tupleSubmodule O n).ι)
  obtain ⟨S, hS, hfac⟩ := exists_covering_tupleFactorization a (F := F.val) s h hloc
  exact ⟨S, hS, fun f hf ↦
    let ⟨l, t, B, h1, h2⟩ := hfac f hf
    ⟨l, t, B, h1, fun k _ ↦ h2 k⟩⟩

end Flat

end DCAG.SheafOfModules
