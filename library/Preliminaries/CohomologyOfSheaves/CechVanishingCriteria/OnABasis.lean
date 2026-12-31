/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueCechVanishing
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Vanishing of cohomology from Čech vanishing on a basis

If a cofinal collection of covers by members of a basis `B`, with finite intersections in `B`, has
vanishing positive Čech cohomology, then the higher cohomology vanishes on every member of `B`
([Stacks, Tag 01EW]).  The coefficients are an abelian category with enough injectives and an exact
functor `T` to the abelian sheaves on `X` which takes injective objects to Čech acyclic sheaves.

The proof is by induction on the degree: the vanishing in degrees `≤ n` gives the vanishing of the
first Čech cohomology of the `n`-cocycles of an injective resolution, and this gives degree `n + 1`.

## Main definitions

* `Cochain Y P q`, `comp`, `mk`, `dd`: Čech cochains of the presheaf `P` for the family `Y`, their
  components and their differential.
* `CechSurj Y P q`: every Čech cocycle of degree `q + 1` is a coboundary.
* `uliftFamily Y`: the family `Y` indexed by a type in a larger universe, with `cochainDown` and
  `cochainUp` on cochains.
* `CechAcyclicInjectives T`: the sheaves underlying injective objects are Čech acyclic.
* `secCochain T Y g`: the map on cochains given by a morphism of coefficients.
* `CechSurjKer T Y dA q`: `CechSurj` for the kernel of `dA`.

## Main results

* `cechAcyclicInjectives_toSheaf`: injective sheaves of modules are Čech acyclic.
* `exists_sec_eq_d_of_isZero`: where `Hᵐ⁺¹(V, F)` vanishes, a section of `Iᵐ⁺¹` over `V` killed by
  the differential is a differential.
* `cechSurjKer_succ`, `cechSurjKer_of_le`: Čech vanishing for the cocycles, by induction.
* `isZero_Hobj_of_cech_isZero_on_basis`: the criterion for these coefficients;
  `isZero_hgroup_of_cech_isZero_on_basis`: for sheaves of modules.

## References

* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis

universe u₂ v₂ t w v u

namespace DCAG.Cohomology.BasisCycles

noncomputable section

attribute [local instance] hasProductsAddCommGrpCat

/-! ### Čech cochains, componentwise -/

section Cochains

variable {X : Type u} [TopologicalSpace X] {κ : Type t} (Y : κ → Opens X)
  (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}) [HasProducts.{t} AddCommGrpCat.{v}]

/-- A degree-`q` Čech cochain of the presheaf `P` for the family `Y`. -/
abbrev Cochain (q : ℕ) : Type v := ToType (((cechComplexFunctor Y).obj P).X q)

/-- The component of a Čech cochain at a tuple: a section of `P` over the intersection the
tuple selects. -/
def comp {q : ℕ} (s : Cochain Y P q) (y : Fin (q + 1) → κ) :
    ToType (P.obj (op (inter Y y))) :=
  ConcreteCategory.hom (π Y P q y) s

/-- The Čech cochain with prescribed components. -/
def mk {q : ℕ} (f : ∀ y : Fin (q + 1) → κ, ToType (P.obj (op (inter Y y)))) : Cochain Y P q :=
  ConcreteCategory.hom (lift Y P fun y ↦ ofElt (f y)) (ULift.up 1)

/-- The components of `mk` are the prescribed sections. -/
@[simp]
theorem comp_mk {q : ℕ} (f : ∀ y : Fin (q + 1) → κ, ToType (P.obj (op (inter Y y))))
    (y : Fin (q + 1) → κ) : comp Y P (mk Y P f) y = f y := by
  rw [comp, mk, ← ConcreteCategory.comp_apply, lift_comp_π, ofElt_apply]

/-- Components at equal tuples, restricted to a common open, agree. -/
theorem res_comp_congr {q : ℕ} (s : Cochain Y P q) {y y' : Fin (q + 1) → κ} (hyy' : y = y')
    {W : Opens X} (h : W ≤ inter Y y) (h' : W ≤ inter Y y') :
    res P h (comp Y P s y) = res P h' (comp Y P s y') := by
  subst hyy'
  rfl

/-- A Čech cochain is determined by its components. -/
theorem cochain_ext {q : ℕ} (s t : Cochain Y P q) (h : ∀ y, comp Y P s y = comp Y P t y) :
    s = t :=
  eq_of_ofElt (DCAG.CategoryTheory.CechComplex.hom_ext Y P fun y ↦ by
    rw [ofElt_comp, ofElt_comp]
    exact congrArg ofElt (h y))

/-- Taking components commutes with subtraction. -/
@[simp]
theorem comp_sub {q : ℕ} (s t : Cochain Y P q) (y : Fin (q + 1) → κ) :
    comp Y P (s - t) y = comp Y P s y - comp Y P t y := map_sub _ _ _

/-- Taking components kills the zero cochain. -/
@[simp]
theorem comp_zero {q : ℕ} (y : Fin (q + 1) → κ) : comp Y P (0 : Cochain Y P q) y = 0 :=
  map_zero _

/-- The Čech differential. -/
def dd {q : ℕ} (s : Cochain Y P q) : Cochain Y P (q + 1) :=
  ConcreteCategory.hom (((cechComplexFunctor Y).obj P).d q (q + 1)) s

/-- **The Čech differential, componentwise.** It is the alternating sum of the restrictions of
the components along the face maps of the tuple. -/
theorem comp_dd {q : ℕ} (s : Cochain Y P q) (x : Fin (q + 2) → κ) :
    comp Y P (dd Y P s) x = ∑ a : Fin (q + 2), (-1 : ℤ) ^ (a : ℕ) •
      res P (FlasqueCech.inter_le_inter Y x a.succAbove) (comp Y P s (x ∘ a.succAbove)) := by
  rw [dd, comp, ← ConcreteCategory.comp_apply, d_comp_π, hom_sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ rfl

/-- The Čech differential commutes with subtraction. -/
@[simp]
theorem dd_sub {q : ℕ} (s t : Cochain Y P q) : dd Y P (s - t) = dd Y P s - dd Y P t :=
  map_sub _ _ _

/-- The Čech differential squares to zero. -/
theorem dd_dd {q : ℕ} (s : Cochain Y P q) : dd Y P (dd Y P s) = 0 := by
  rw [dd, dd, ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
  exact AddMonoidHom.zero_apply _

/-- `CechSurj Y P q` says that every Čech cocycle of degree `q + 1` is a Čech coboundary; it is
the element form of the vanishing of the degree-`q + 1` Čech cohomology, see
`cechSurj_iff_isZero_homology`. -/
def CechSurj (q : ℕ) : Prop :=
  ∀ s : Cochain Y P (q + 1), dd Y P s = 0 → ∃ b : Cochain Y P q, dd Y P b = s

/-- **Čech vanishing in element form.** The degree-`q + 1` Čech cohomology vanishes exactly when
every Čech cocycle of degree `q + 1` is a Čech coboundary. -/
theorem cechSurj_iff_isZero_homology (q : ℕ) :
    CechSurj Y P q ↔ IsZero (((cechComplexFunctor Y).obj P).homology (q + 1)) := by
  rw [isZero_homology_succ_iff]
  exact Iff.rfl

end Cochains

/-! ### Reindexing the family along `ULift` -/

section ULiftFamily

variable {X : Type u} [TopologicalSpace X] {κ : Type u} (Y : κ → Opens X)
  (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{max u w})

/-- The family `Y` reindexed by a universe-lifted copy of its index type. -/
def uliftFamily : ULift.{w} κ → Opens X := fun i ↦ Y i.down

/-- The intersection selected by a tuple is contained in the one selected by the tuple of
lifted indices; in fact the two are equal. -/
theorem inter_le_uliftFamily {m : ℕ} (y : Fin m → κ) :
    inter Y y ≤ inter (uliftFamily Y : ULift.{w} κ → Opens X) fun a ↦ ULift.up (y a) :=
  leOfHom (interLift (uliftFamily Y : ULift.{w} κ → Opens X) fun a ↦ interπ Y y a)

/-- The intersection selected by a tuple of lifted indices is contained in the one selected by
the underlying tuple; in fact the two are equal. -/
theorem uliftFamily_inter_le {m : ℕ} (x : Fin m → ULift.{w} κ) :
    inter (uliftFamily Y : ULift.{w} κ → Opens X) x ≤ inter Y fun a ↦ (x a).down :=
  leOfHom (interLift Y fun a ↦ interπ (uliftFamily Y : ULift.{w} κ → Opens X) x a)

/-- The components of a Čech cochain, read as components of a cochain for the reindexed
family. -/
def cochainDownComp {q : ℕ} (s : Cochain Y P q) (x : Fin (q + 1) → ULift.{w} κ) :
    ToType (P.obj (op (inter (uliftFamily Y : ULift.{w} κ → Opens X) x))) :=
  res P (uliftFamily_inter_le Y x) (comp Y P s fun a ↦ (x a).down)

/-- The components of a Čech cochain for the reindexed family, read as components of a cochain
for the family. -/
def cochainUpComp {q : ℕ} (s : Cochain (uliftFamily Y : ULift.{w} κ → Opens X) P q)
    (y : Fin (q + 1) → κ) : ToType (P.obj (op (inter Y y))) :=
  res P (inter_le_uliftFamily Y y)
    (comp (uliftFamily Y : ULift.{w} κ → Opens X) P s fun a ↦ ULift.up (y a))

/-- A Čech cochain for the family, read as a Čech cochain for the reindexed family. -/
def cochainDown {q : ℕ} (s : Cochain Y P q) :
    Cochain (uliftFamily Y : ULift.{w} κ → Opens X) P q :=
  mk (uliftFamily Y : ULift.{w} κ → Opens X) P (cochainDownComp Y P s)

/-- A Čech cochain for the reindexed family, read as a Čech cochain for the family. -/
def cochainUp {q : ℕ} (s : Cochain (uliftFamily Y : ULift.{w} κ → Opens X) P q) :
    Cochain Y P q :=
  mk Y P (cochainUpComp Y P s)

/-- The components of the reindexed cochain. -/
@[simp]
theorem comp_cochainDown {q : ℕ} (s : Cochain Y P q) (x : Fin (q + 1) → ULift.{w} κ) :
    comp (uliftFamily Y : ULift.{w} κ → Opens X) P (cochainDown Y P s) x
      = res P (uliftFamily_inter_le Y x) (comp Y P s fun a ↦ (x a).down) :=
  comp_mk (uliftFamily Y : ULift.{w} κ → Opens X) P (cochainDownComp Y P s) x

/-- The components of the cochain reindexed back. -/
@[simp]
theorem comp_cochainUp {q : ℕ} (s : Cochain (uliftFamily Y : ULift.{w} κ → Opens X) P q)
    (y : Fin (q + 1) → κ) :
    comp Y P (cochainUp Y P s) y = res P (inter_le_uliftFamily Y y)
      (comp (uliftFamily Y : ULift.{w} κ → Opens X) P s fun a ↦ ULift.up (y a)) :=
  comp_mk Y P (cochainUpComp Y P s) y

/-- Reindexing kills the zero cochain. -/
theorem cochainDown_zero {q : ℕ} : cochainDown Y P (0 : Cochain Y P q) = 0 := by
  refine cochain_ext (uliftFamily Y : ULift.{w} κ → Opens X) P _ _ fun x ↦ ?_
  rw [comp_cochainDown, comp_zero, comp_zero, res_zero]

/-- Reindexing commutes with the Čech differential. -/
theorem dd_cochainDown {q : ℕ} (s : Cochain Y P q) :
    dd (uliftFamily Y : ULift.{w} κ → Opens X) P (cochainDown Y P s)
      = cochainDown Y P (dd Y P s) := by
  refine cochain_ext (uliftFamily Y : ULift.{w} κ → Opens X) P _ _ fun x ↦ ?_
  rw [comp_dd, comp_cochainDown, comp_dd, res_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [comp_cochainDown, res_res, res_zsmul, res_res]
  exact congrArg _ (res_comp_congr Y P s rfl _ _)

/-- Reindexing back commutes with the Čech differential. -/
theorem dd_cochainUp {q : ℕ} (s : Cochain (uliftFamily Y : ULift.{w} κ → Opens X) P q) :
    dd Y P (cochainUp Y P s)
      = cochainUp Y P (dd (uliftFamily Y : ULift.{w} κ → Opens X) P s) := by
  refine cochain_ext Y P _ _ fun y ↦ ?_
  rw [comp_dd, comp_cochainUp, comp_dd, res_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [comp_cochainUp, res_res, res_zsmul, res_res]
  exact congrArg _ (res_comp_congr (uliftFamily Y : ULift.{w} κ → Opens X) P s rfl _ _)

/-- Reindexing and reindexing back is the identity. -/
theorem cochainUp_cochainDown {q : ℕ} (s : Cochain Y P q) :
    cochainUp Y P (cochainDown Y P s : Cochain (uliftFamily Y : ULift.{w} κ → Opens X) P q)
      = s := by
  refine cochain_ext Y P _ _ fun y ↦ ?_
  rw [comp_cochainUp, comp_cochainDown, res_res,
    res_comp_congr Y P s rfl _ (le_refl (inter Y y)), res_id]

/-- **Čech vanishing is insensitive to reindexing along `ULift`.** -/
theorem cechSurj_of_uliftFamily (q : ℕ)
    (h : CechSurj (uliftFamily Y : ULift.{w} κ → Opens X) P q) : CechSurj Y P q := by
  intro s hs
  obtain ⟨b, hb⟩ := h (cochainDown Y P s) (by rw [dd_cochainDown, hs, cochainDown_zero])
  exact ⟨cochainUp Y P b, by rw [dd_cochainUp, hb, cochainUp_cochainDown]⟩

end ULiftFamily

/-! ### Čech acyclicity of the injective objects -/

section Flasque

variable {X : Type u} [TopologicalSpace X]

/-- `CechAcyclicInjectives T` says that the abelian sheaf underlying an injective coefficient
object has vanishing positive-degree Čech cohomology — in the element form `CechSurj` — for
every family of open subsets indexed by a type in the universe of the space. -/
def CechAcyclicInjectives {𝒜 : Type u₂} [Category.{v₂} 𝒜]
    (T : 𝒜 ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}) : Prop :=
  ∀ A : 𝒜, Injective A → ∀ {κ : Type u} (Y : κ → Opens X) (q : ℕ),
    CechSurj Y (abPresheaf T A) q

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{v})

/-- The sheaf of abelian groups underlying a sheaf of modules, read as a sheaf on the bundled
topological space. -/
def topSheaf (A : SheafOfModules.{max u w} R) :
    TopCat.Sheaf AddCommGrpCat.{max u w} (TopCat.of X) :=
  (SheafOfModules.toSheaf R).obj A

/-- **An injective sheaf of modules is flasque**: its restriction maps are surjective, by
`DCAG.Cohomology.InjectiveRestriction.injective_restriction_surjective` ([Stacks, Tag 01EA]). -/
@[ega "0 12.2.1" "partial", sga "4 V 4.6" "special case"]
instance isFlasque_topSheaf (A : SheafOfModules.{max u w} R) [Injective A] :
    (topSheaf R A).IsFlasque where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    obtain ⟨x, hx⟩ := DCAG.Cohomology.InjectiveRestriction.injective_restriction_surjective
      R A (leOfHom i.unop) y
    exact ⟨x, hx⟩

/-- **The positive-degree Čech cohomology of an injective sheaf of modules vanishes**, for every
family of open subsets. -/
theorem cechSurj_of_injective {κ : Type u} (Y : κ → Opens X) (A : SheafOfModules.{max u w} R)
    [Injective A] (q : ℕ) : CechSurj Y (abPresheaf (SheafOfModules.toSheaf R) A) q := by
  refine cechSurj_of_uliftFamily Y (abPresheaf (SheafOfModules.toSheaf R) A) q ?_
  rw [cechSurj_iff_isZero_homology]
  exact DCAG.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque
    (topSheaf R A) (⨆ i, (uliftFamily Y : ULift.{w} κ → Opens X) i)
    (uliftFamily Y : ULift.{w} κ → Opens X) rfl (q + 1) (Nat.succ_pos q)

/-- **Injective sheaves of modules are Čech-acyclic**: the sheaf of abelian groups
underlying an injective sheaf of modules is Čech-acyclic in positive degrees. -/
theorem cechAcyclicInjectives_toSheaf :
    CechAcyclicInjectives (SheafOfModules.toSheaf.{max u w} R) := fun A hA _ Y q ↦
  have := hA
  cechSurj_of_injective R Y A q

end Flasque

/-! ### Čech cochains with values in the coefficients -/

section SecCochain

variable {X : Type u} [TopologicalSpace X] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  (T : 𝒜 ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u w})

/-- The map on sections induced by a morphism of coefficients is additive, so it commutes
with finite sums. -/
theorem sec_sum {A A' : 𝒜} (g : A ⟶ A') (W : Opens X) {ι : Type*}
    (G : Finset ι) (f : ι → ToType ((abPresheaf T A).obj (op W))) :
    sec T g W (∑ i ∈ G, f i) = ∑ i ∈ G, sec T g W (f i) := map_sum _ _ _

variable {κ : Type u} (Y : κ → Opens X) {A A' : 𝒜} (g : A ⟶ A')

/-- The Čech cochain obtained by applying a morphism of coefficients to each component. -/
def secCochain {q : ℕ} (s : Cochain Y (abPresheaf T A) q) : Cochain Y (abPresheaf T A') q :=
  mk Y (abPresheaf T A') fun y ↦ sec T g (inter Y y) (comp Y (abPresheaf T A) s y)

/-- The components of `secCochain`. -/
@[simp]
theorem comp_secCochain {q : ℕ} (s : Cochain Y (abPresheaf T A) q) (y : Fin (q + 1) → κ) :
    comp Y (abPresheaf T A') (secCochain T Y g s) y
      = sec T g (inter Y y) (comp Y (abPresheaf T A) s y) :=
  comp_mk Y (abPresheaf T A') _ y

/-- Applying a morphism of coefficients commutes with the Čech differential. -/
theorem dd_secCochain {q : ℕ} (s : Cochain Y (abPresheaf T A) q) :
    dd Y (abPresheaf T A') (secCochain T Y g s)
      = secCochain T Y g (dd Y (abPresheaf T A) s) := by
  refine cochain_ext Y (abPresheaf T A') _ _ fun x ↦ ?_
  rw [comp_dd, comp_secCochain, comp_dd, sec_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [comp_secCochain, res_sec, sec_zsmul]

/-- Applying a morphism of coefficients kills the zero cochain. -/
@[simp]
theorem secCochain_zero {q : ℕ} : secCochain T Y g (0 : Cochain Y (abPresheaf T A) q) = 0 := by
  refine cochain_ext Y (abPresheaf T A') _ _ fun y ↦ ?_
  rw [comp_secCochain, comp_zero, comp_zero, sec_zero]

/-- A cochain all of whose components are killed by a morphism of coefficients is killed
by it. -/
theorem secCochain_eq_zero {q : ℕ} (s : Cochain Y (abPresheaf T A) q)
    (hs : ∀ y, sec T g (inter Y y) (comp Y (abPresheaf T A) s y) = 0) :
    secCochain T Y g s = 0 := by
  refine cochain_ext Y (abPresheaf T A') _ _ fun y ↦ ?_
  rw [comp_secCochain, comp_zero, hs]

/-- Applying a morphism of coefficients commutes with subtraction. -/
theorem secCochain_sub {q : ℕ} (s t : Cochain Y (abPresheaf T A) q) :
    secCochain T Y g (s - t) = secCochain T Y g s - secCochain T Y g t := by
  refine cochain_ext Y (abPresheaf T A') _ _ fun y ↦ ?_
  rw [comp_secCochain, comp_sub, comp_sub, comp_secCochain, comp_secCochain, sec_sub]

end SecCochain

/-! ### Čech cochains with values in the cocycles of an injective resolution -/

section Staircase

variable {X : Type u} [TopologicalSpace X] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  (T : 𝒜 ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u w})
  {κ : Type u} (Y : κ → Opens X)

/-- `CechSurjKer T Y dA q` says that every Čech cocycle of degree `q + 1` whose components are
killed by `dA` is the Čech coboundary of a cochain whose components are killed by `dA`; for `dA`
the `m`-th differential of an injective resolution this is the vanishing of the degree-`q + 1`
Čech cohomology of the object of `m`-cocycles. -/
def CechSurjKer {A A' : 𝒜} (dA : A ⟶ A') (q : ℕ) : Prop :=
  ∀ s : Cochain Y (abPresheaf T A) (q + 1),
    (∀ y, sec T dA (inter Y y) (comp Y (abPresheaf T A) s y) = 0) →
      dd Y (abPresheaf T A) s = 0 →
        ∃ b : Cochain Y (abPresheaf T A) q,
          (∀ y, sec T dA (inter Y y) (comp Y (abPresheaf T A) b y) = 0) ∧
            dd Y (abPresheaf T A) b = s

variable [Abelian 𝒜] [T.Additive] [PreservesFiniteLimits T]

variable {G A A' : 𝒜} (ιG : G ⟶ A) {dA : A ⟶ A'}
  (hzero : ιG ≫ dA = 0) (hker : IsLimit (KernelFork.ofι ιG hzero))

omit [PreservesFiniteLimits T] in
include hzero in
/-- The components of a cochain pushed forward along the inclusion of a kernel are killed by the
morphism whose kernel it is. -/
theorem sec_comp_secCochain_eq_zero {q : ℕ} (s : Cochain Y (abPresheaf T G) q)
    (y : Fin (q + 1) → κ) :
    sec T dA (inter Y y) (comp Y (abPresheaf T A) (secCochain T Y ιG s) y) = 0 := by
  rw [comp_secCochain, sec_sec, hzero, sec_of_zero]

include hzero hker in
/-- A cochain with values in a kernel is determined by its image. -/
theorem secCochain_injective {q : ℕ} (s t : Cochain Y (abPresheaf T G) q)
    (h : secCochain T Y ιG s = secCochain T Y ιG t) : s = t := by
  refine cochain_ext Y (abPresheaf T G) _ _ fun y ↦ ?_
  refine injective_sec_of_isLimit T ιG hzero hker (inter Y y) ?_
  rw [← comp_secCochain T Y ιG s y, ← comp_secCochain T Y ιG t y, h]

include hzero hker in
/-- A cochain whose components are killed by `dA` comes from a cochain with values in the
kernel. -/
theorem exists_secCochain_eq {q : ℕ} (s : Cochain Y (abPresheaf T A) q)
    (hs : ∀ y, sec T dA (inter Y y) (comp Y (abPresheaf T A) s y) = 0) :
    ∃ c : Cochain Y (abPresheaf T G) q, secCochain T Y ιG c = s := by
  choose c hc using fun y : Fin (q + 1) → κ ↦
    exists_sec_eq_of_isLimit T ιG hzero hker (inter Y y) _ (hs y)
  refine ⟨mk Y (abPresheaf T G) c, cochain_ext Y (abPresheaf T A) _ _ fun y ↦ ?_⟩
  rw [comp_secCochain, comp_mk, hc]

include ιG hzero hker in
/-- **Čech vanishing for a kernel, read off the ambient coefficients.** -/
theorem cechSurjKer_of_cechSurj (q : ℕ) (h : CechSurj Y (abPresheaf T G) q) :
    CechSurjKer T Y dA q := by
  intro s hs hdd
  obtain ⟨c, hc⟩ := exists_secCochain_eq T Y ιG hzero hker s hs
  have hcdd : dd Y (abPresheaf T G) c = 0 := by
    refine secCochain_injective T Y ιG hzero hker _ _ ?_
    rw [← dd_secCochain, hc, hdd, secCochain_zero]
  obtain ⟨b, hb⟩ := h c hcdd
  refine ⟨secCochain T Y ιG b, sec_comp_secCochain_eq_zero T Y ιG hzero b, ?_⟩
  rw [dd_secCochain, hb, hc]

include ιG hzero hker in
/-- **Čech vanishing for a kernel, in the form `CechSurj`.** -/
theorem cechSurj_of_cechSurjKer (q : ℕ) (h : CechSurjKer T Y dA q) :
    CechSurj Y (abPresheaf T G) q := by
  intro s hs
  obtain ⟨b, hbker, hb⟩ := h (secCochain T Y ιG s) (sec_comp_secCochain_eq_zero T Y ιG hzero s)
    (by rw [dd_secCochain, hs, secCochain_zero])
  obtain ⟨c, hc⟩ := exists_secCochain_eq T Y ιG hzero hker b hbker
  refine ⟨c, secCochain_injective T Y ιG hzero hker _ _ ?_⟩
  rw [← dd_secCochain, hc, hb]

variable [PreservesFiniteColimits T]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}]
  [EnoughInjectives 𝒜]

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}] in
/-- **Lifting through the resolution.** If `Hᵐ⁺¹(V, F)` vanishes, then a section of `Iᵐ⁺¹` over
`V` killed by the next differential is the image under the differential of a section of `Iᵐ`. -/
theorem exists_sec_eq_d_of_isZero {F : 𝒜} (I : InjectiveResolution F)
    (V : Opens X) (m : ℕ) (hV : IsZero (Hobj T V (m + 1) F))
    (z : ToType ((abPresheaf T (I.cocomplex.X (m + 1))).obj (op V)))
    (hz : sec T (I.cocomplex.d (m + 1) (m + 2)) V z = 0) :
    ∃ y : ToType ((abPresheaf T (I.cocomplex.X m)).obj (op V)),
      sec T (I.cocomplex.d m (m + 1)) V y = z := by
  have hex : IsZero ((secComplex T I V).homology (m + 1)) :=
    IsZero.of_iso hV (I.isoRightDerivedObj (secFunctor T V) (m + 1)).symm
  exact (isZero_homology_succ_iff m).1 hex z hz

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}] in
/-- **The inductive step.** Assume that `Hᵐ⁺¹(V, F)` vanishes over every intersection `V` of members
of the family, and that every Čech cocycle of degree `q + 2` with values in the `m`-cocycles of `I`
is a coboundary there.  Then every Čech cocycle of degree `q + 1` with values in the `m +
1`-cocycles is a coboundary. -/
theorem cechSurjKer_succ (hacyc : CechAcyclicInjectives T) {F : 𝒜}
    (I : InjectiveResolution F) (m q : ℕ)
    (hH : ∀ (k : ℕ) (y : Fin (k + 1) → κ), IsZero (Hobj T (inter Y y) (m + 1) F))
    (ih : CechSurjKer T Y (I.cocomplex.d m (m + 1)) (q + 1)) :
    CechSurjKer T Y (I.cocomplex.d (m + 1) (m + 2)) q := by
  intro c hcker hcdd
  choose b hb using fun x : Fin (q + 2) → κ ↦
    exists_sec_eq_d_of_isZero T I (inter Y x) m (hH _ x)
      (comp Y (abPresheaf T (I.cocomplex.X (m + 1))) c x) (hcker x)
  have hBc : secCochain T Y (I.cocomplex.d m (m + 1))
      (mk Y (abPresheaf T (I.cocomplex.X m)) b) = c := by
    refine cochain_ext Y (abPresheaf T (I.cocomplex.X (m + 1))) _ _ fun x ↦ ?_
    rw [comp_secCochain, comp_mk, hb]
  set B := mk Y (abPresheaf T (I.cocomplex.X m)) b
  have hEker : ∀ y, sec T (I.cocomplex.d m (m + 1)) (inter Y y)
      (comp Y (abPresheaf T (I.cocomplex.X m)) (dd Y (abPresheaf T (I.cocomplex.X m)) B) y)
      = 0 := by
    intro y
    have hz : comp Y (abPresheaf T (I.cocomplex.X (m + 1)))
        (secCochain T Y (I.cocomplex.d m (m + 1))
          (dd Y (abPresheaf T (I.cocomplex.X m)) B)) y = 0 := by
      rw [← dd_secCochain, hBc, hcdd, comp_zero]
    rw [comp_secCochain] at hz
    exact hz
  obtain ⟨h, hhker, hh⟩ := ih _ hEker (dd_dd Y (abPresheaf T (I.cocomplex.X m)) B)
  obtain ⟨a, ha⟩ := hacyc (I.cocomplex.X m) (I.injective m) Y q (B - h) (by
    rw [dd_sub, hh, sub_self])
  refine ⟨secCochain T Y (I.cocomplex.d m (m + 1)) a, fun y ↦ ?_, ?_⟩
  · rw [comp_secCochain, sec_sec, I.cocomplex.d_comp_d, sec_of_zero]
  · rw [dd_secCochain, ha, secCochain_sub, hBc,
      secCochain_eq_zero T Y (I.cocomplex.d m (m + 1)) h hhker, sub_zero]

omit [PreservesFiniteColimits T]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}] in
/-- **Čech vanishing for the cocycles.** Let `Hʲ(V, F)` vanish for `0 < j ≤ n` over every
intersection of members of the family, and let the positive Čech cohomology of `F` vanish.  Then,
for `m ≤ n`, every Čech cocycle with values in the `m`-cocycles of `I` is a coboundary. -/
theorem cechSurjKer_of_le (hacyc : CechAcyclicInjectives T) {F : 𝒜}
    (I : InjectiveResolution F) (n : ℕ)
    (hCech : ∀ q, CechSurj Y (abPresheaf T F) q)
    (hH : ∀ j, 0 < j → j ≤ n → ∀ (k : ℕ) (y : Fin (k + 1) → κ),
      IsZero (Hobj T (inter Y y) j F))
    (m : ℕ) (hm : m ≤ n) : ∀ q, CechSurjKer T Y (I.cocomplex.d m (m + 1)) q := by
  induction m with
  | zero =>
    intro q
    exact cechSurjKer_of_cechSurj T Y (resolutionι I) (resolutionι_comp_d I)
      (isLimitKernelForkι I) q (hCech q)
  | succ m ihm =>
    intro q
    exact cechSurjKer_succ T Y hacyc I m q (hH (m + 1) (Nat.succ_pos m) hm)
      (ihm (Nat.le_of_succ_le hm) (q + 1))

end Staircase

/-! ### The criterion for general coefficients -/

section Main

variable {X : Type u} [TopologicalSpace X] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Abelian 𝒜]
  (T : 𝒜 ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u w})
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}]
  [EnoughInjectives 𝒜]

/-- **Vanishing of cohomology from Čech vanishing on a basis, up to a given degree.** Let the covers
in `Cov` consist of members of `B`, with finite intersections in `B`, and refine every cover of a
member of `B`. If the positive Čech cohomology of `F` vanishes for them, then `Hʲ(V, F)` vanishes
over every member `V` of `B`, for every `j` with `0 < j ≤ n`. -/
theorem isZero_Hobj_of_le (hacyc : CechAcyclicInjectives T) (F : 𝒜) (B : Set (Opens X))
    (Cov : Set (OpenCover X))
    (hCovBasis : ∀ U ∈ Cov, U.carrier ∈ B ∧ (∀ i, U.obj i ∈ B) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → U.ι), (⨅ k, U.obj (s k)) ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ V : OpenCover X, V.carrier = U →
      ∃ W ∈ Cov, W.carrier = U ∧ W.Refines V)
    (hCech : ∀ U ∈ Cov, ∀ n : ℕ, 0 < n →
      IsZero (((cechComplexFunctor U.obj).obj (abPresheaf T F)).homology n))
    (I : InjectiveResolution F) (n : ℕ) :
    ∀ V ∈ B, ∀ j, 0 < j → j ≤ n → IsZero (Hobj T V j F) := by
  induction n with
  | zero => exact fun V _ j hj hjn ↦ absurd (hj.trans_le hjn) (lt_irrefl 0)
  | succ n ihn =>
    intro V hV j hj hjn
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact ihn V hV j hj (Nat.lt_succ_iff.mp hlt)
    · obtain rfl : j = n + 1 := le_antisymm hjn hge
      have hcyc : ∀ W ∈ Cov, IsZero (((cechComplexFunctor W.obj).obj
          (abPresheaf T (I.cocomplex.cycles n))).homology 1) := by
        intro W hW
        refine (cechSurj_iff_isZero_homology W.obj
          (abPresheaf T (I.cocomplex.cycles n)) 0).1 ?_
        refine cechSurj_of_cechSurjKer T W.obj (I.cocomplex.iCycles n)
          (I.cocomplex.iCycles_d n (n + 1))
          (I.cocomplex.cyclesIsKernel n (n + 1) (by simp)) 0 ?_
        refine cechSurjKer_of_le T W.obj hacyc I n (fun q ↦ ?_) (fun j hj hjn k y ↦ ?_)
          n le_rfl 0
        · exact (cechSurj_iff_isZero_homology W.obj (abPresheaf T F) q).2
            (hCech W hW (q + 1) (Nat.succ_pos q))
        · refine ihn (inter W.obj y) ?_ j hj hjn
          rw [inter_eq_iInf]
          exact (hCovBasis W hW).2.2 k y
      exact isZero_Hobj_succ_of_cech_isZero T I n (I.cocomplex.iCycles n)
        (I.cocomplex.iCycles_d n (n + 1)) (I.cocomplex.cyclesIsKernel n (n + 1) (by simp))
        B Cov hCovCofinal hcyc V hV

/-- **Vanishing of cohomology from Čech vanishing on a basis, for an arbitrary category of
coefficients.** Let `B` be a basis of open subsets of `X` and let `Cov` be a collection of open
covers by members of `B` whose finite intersections also lie in `B`. If every open cover of a member
of `B` is refined by a member of `Cov` covering it, and the positive-degree Čech cohomology of `F`
vanishes for every cover in `Cov`, then the higher cohomology of `F` vanishes over every member of
`B`.

The hypothesis that `B` is a basis is not used. -/
theorem isZero_Hobj_of_cech_isZero_on_basis (hacyc : CechAcyclicInjectives T) (F : 𝒜)
    (B : Set (Opens X)) (_hB : Opens.IsBasis B) (Cov : Set (OpenCover X))
    (hCovBasis : ∀ U ∈ Cov, U.carrier ∈ B ∧ (∀ i, U.obj i ∈ B) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → U.ι), (⨅ k, U.obj (s k)) ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ V : OpenCover X, V.carrier = U →
      ∃ W ∈ Cov, W.carrier = U ∧ W.Refines V)
    (hCech : ∀ U ∈ Cov, ∀ n : ℕ, 0 < n →
      IsZero (((cechComplexFunctor U.obj).obj (abPresheaf T F)).homology n))
    (U : Opens X) (hU : U ∈ B) (n : ℕ) (hn : 0 < n) :
    IsZero (Hobj T U n F) :=
  isZero_Hobj_of_le T hacyc F B Cov hCovBasis hCovCofinal hCech
    (InjectiveResolution.of F) n U hU n hn le_rfl

end Main

/-! ### The criterion for sheaves of modules -/

section Modules

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{v})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u w}]
  [EnoughInjectives (SheafOfModules.{max u w} R)]

/-- **Vanishing of cohomology from Čech vanishing on a basis** ([Stacks, Tag 01EW]). Let `B` be a
basis of open subsets of a ringed space and let `Cov` be a collection of open covers by members of
`B` whose finite intersections also lie in `B`.  If every open cover of a member of `B` is refined
by a member of `Cov` covering it, and the positive-degree Čech cohomology of `F` vanishes for every
cover in `Cov`, then the higher cohomology of `F` vanishes over every member of `B`.

The hypothesis that `B` is a basis is not used. -/
@[stacks 01EW]
theorem isZero_hgroup_of_cech_isZero_on_basis (F : SheafOfModules.{max u w} R)
    (B : Set (Opens X)) (_hB : Opens.IsBasis B) (Cov : Set (OpenCover X))
    (hCovBasis : ∀ U ∈ Cov, U.carrier ∈ B ∧ (∀ i, U.obj i ∈ B) ∧
      ∀ (p : ℕ) (s : Fin (p + 1) → U.ι), (⨅ k, U.obj (s k)) ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ V : OpenCover X, V.carrier = U →
      ∃ W ∈ Cov, W.carrier = U ∧ W.Refines V)
    (hCech : ∀ U ∈ Cov, ∀ n : ℕ, 0 < n → CechCohomologyIsZero R F U n)
    (U : Opens X) (hU : U ∈ B) (n : ℕ) (hn : 0 < n) :
    IsZero (Hgroup R U n F) :=
  isZero_Hobj_of_cech_isZero_on_basis (SheafOfModules.toSheaf R)
    (cechAcyclicInjectives_toSheaf R) F B _hB Cov hCovBasis hCovCofinal hCech U hU n hn

end Modules

end

end DCAG.Cohomology.BasisCycles

end
