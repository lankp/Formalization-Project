/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackUnitGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleLocalSummand
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Local generators of the pullback of a sheaf of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces and `F` a sheaf of modules on `Y`. A section `s` of
`F` over `V` has an image in `f^*F` over `f⁻¹V`.

## Main results

* `DCAG.PullbackUnitGenerators.spanSieve_mem`: every section of `f^*F` is locally a linear
  combination of restrictions of these images.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096) — pullback of sheaves of
  modules along a morphism of ringed spaces.
* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI) — pullback and the tensor,
  exterior and symmetric algebras of a sheaf of modules; its proof uses local generation of `f^*F`
  by pullback-unit sections.
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH) — epimorphisms of sheaves of
  modules are the locally surjective morphisms.
-/

@[expose] public section

open CategoryTheory Opposite Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction

universe v₁ v₂ u₁ u₂ v u

namespace DCAG.Adjunction

/-! ### A criterion for an epimorphism -/

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  {L : A ⥤ B} {Rt : B ⥤ A} (adj : L ⊣ Rt) [Rt.Additive]

/-- A morphism `i` to `L.obj M` is an epimorphism if every morphism out of `L.obj M` that `i` kills
corresponds to zero under the adjunction. -/
theorem epi_of_unit_comp_map_eq_zero {M : A} {S : B} (i : S ⟶ L.obj M)
    (h : ∀ (Z : B) (g : L.obj M ⟶ Z), i ≫ g = 0 → adj.unit.app M ≫ Rt.map g = 0) :
    Epi i := by
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z g hg
  refine (adj.homEquiv M Z).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  exact h Z g hg

end DCAG.Adjunction

namespace DCAG.SheafOfModules

/-! ### The submodule spanned by a family of local sections -/

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The presheaf submodule of a sheaf of modules `N` spanned by a family `T` of local sections: over
an object `X`, the span of all restrictions to `X` of members of `T`. -/
noncomputable def spanSubmodule (N : SheafOfModules.{u} R)
    (T : ∀ X : Cᵒᵖ, Set (N.val.obj X)) : PresheafOfModules.Submodule N.val where
  obj X := Submodule.span (R.obj.obj X)
    {y | ∃ (Z : Cᵒᵖ) (g : Z ⟶ X) (z : N.val.obj Z), z ∈ T Z ∧ N.val.map g z = y}
  map {X Y} h := by
    rw [Submodule.span_le]
    rintro y ⟨Z, g, z, hz, rfl⟩
    exact Submodule.subset_span ⟨Z, g ≫ h, z, hz, N.val.map_comp_apply g h z⟩

variable {N : SheafOfModules.{u} R} {T : ∀ X : Cᵒᵖ, Set (N.val.obj X)}

/-- A restriction of a member of the family lies in the span. -/
theorem map_mem_spanSubmodule {X Z : Cᵒᵖ} (g : Z ⟶ X) {z : N.val.obj Z} (hz : z ∈ T Z) :
    N.val.map g z ∈ (spanSubmodule N T).obj X :=
  Submodule.subset_span ⟨Z, g, z, hz, rfl⟩

/-- The sieve of arrows along which a section restricts into the span of a family of local
sections. -/
def spanSieve (N : SheafOfModules.{u} R) (T : ∀ X : Cᵒᵖ, Set (N.val.obj X)) {X : Cᵒᵖ}
    (x : N.val.obj X) : Sieve X.unop where
  arrows W i := N.val.map i.op x ∈ (spanSubmodule N T).obj (op W)
  downward_closed := by
    intro W W' i hi j
    have := (spanSubmodule N T).map_mem j.op hi
    rwa [← PresheafOfModules.map_comp_apply, ← op_comp] at this

/-- An arrow lies in the sieve if and only if the restriction along it lies in the span. -/
theorem spanSieve_arrows {X : Cᵒᵖ} (x : N.val.obj X) {W : C} (i : W ⟶ X.unop) :
    (spanSieve N T x).arrows i ↔ N.val.map i.op x ∈ (spanSubmodule N T).obj (op W) :=
  Iff.rfl

/-- The subsheaf of sections which lie *locally* in the span of a family of local sections. -/
noncomputable def localSpan (N : SheafOfModules.{u} R)
    (T : ∀ X : Cᵒᵖ, Set (N.val.obj X)) : N.Submodule :=
  localImage (spanSubmodule N T).ι

/-- An element of a subobject, read in the ambient module, lies in the subobject's carrier. -/
private theorem mem_of_val_eq {P : N.val.Submodule} {X : Cᵒᵖ} {y : N.val.obj X}
    (t : P.obj X) (h : Subtype.val t = y) : y ∈ P.obj X :=
  h ▸ t.2

/-- Membership in the local span is exactly the covering of the span sieve. -/
theorem mem_localSpan_iff {X : Cᵒᵖ} (x : N.val.obj X) :
    x ∈ (localSpan N T).obj X ↔ spanSieve N T x ∈ J X.unop := by
  refine ⟨fun hx => J.superset_covering ?_ hx, fun hx => J.superset_covering ?_ hx⟩
  · rintro W i ⟨t, ht⟩
    exact mem_of_val_eq t ht
  · intro W i hi
    exact ⟨⟨N.val.map i.op x, hi⟩, rfl⟩

/-- A member of the family lies in the local span. -/
theorem mem_localSpan {X : Cᵒᵖ} {x : N.val.obj X} (hx : x ∈ T X) :
    x ∈ (localSpan N T).obj X :=
  (mem_localSpan_iff x).2 (J.superset_covering (fun _ i _ =>
    map_mem_spanSubmodule (T := T) i.op hx) (J.top_mem _))

/-- An arrow lies in the sieve of a section if and only if the restriction along it lies in the
local span. -/
theorem mem_sieveOfSection_iff {X : Cᵒᵖ} (x : N.val.obj X) {W : C} (i : W ⟶ X.unop) :
    ((localSpan N T).toSubfunctor.sieveOfSection x).arrows i ↔
      N.val.map i.op x ∈ (localSpan N T).obj (op W) :=
  Iff.rfl

/-- A morphism killing the local span kills every section lying in it. -/
theorem apply_eq_zero_of_mem_localSpan {Z : SheafOfModules.{u} R}
    (g : N ⟶ Z) (hg : (localSpan N T).ι ≫ g = 0) {X : Cᵒᵖ} {x : N.val.obj X}
    (hx : x ∈ (localSpan N T).obj X) : g.val.app X x = 0 :=
  congrArg (fun φ : (localSpan N T).toSheafOfModules ⟶ Z => φ.val.app X ⟨x, hx⟩) hg

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If the inclusion of the local span is an epimorphism, every section lies in the local span. -/
theorem mem_localSpan_of_epi_ι [Epi (localSpan N T).ι] {X : Cᵒᵖ} (x : N.val.obj X) :
    x ∈ (localSpan N T).obj X := by
  refine (localSpan N T).isSheaf x (J.superset_covering ?_
    (EpiMono.imageSieve_mem_of_epi (localSpan N T).ι x))
  rintro W i ⟨t, ht⟩
  exact mem_of_val_eq t ht

/-- If the inclusion of the local span of a family is an epimorphism, every section of the sheaf
restricts into the span of that family along a covering sieve. -/
theorem spanSieve_mem_of_epi_ι [Epi (localSpan N T).ι] {X : Cᵒᵖ} (x : N.val.obj X) :
    spanSieve N T x ∈ J X.unop :=
  (mem_localSpan_iff x).1 (mem_localSpan_of_epi_ι x)

/-! ### The sections produced by `SheafOfModules.GeneratingSections.map` -/

section Transport

variable {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}
  {S : Sheaf J' RingCat.{u}} [HasSheafify J' AddCommGrpCat.{u}]
  [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (F : _root_.SheafOfModules.{u} R ⥤ _root_.SheafOfModules.{u} S)
  (η : _root_.SheafOfModules.unit S ≅ F.obj (_root_.SheafOfModules.unit R))

/-- The transport of a global section along a functor equipped with a unitor: a global section
of `M` is a morphism out of the unit, and its image under `F`, precomposed with the unitor, is
a morphism out of the unit of the target, i.e. a global section of `F.obj M`. -/
noncomputable def transportSection {M : _root_.SheafOfModules.{u} R} (t : M.sections) :
    (F.obj M).sections :=
  (F.obj M).unitHomEquiv (η.hom ≫ F.map (M.unitHomEquiv.symm t))

end Transport

end DCAG.SheafOfModules

namespace DCAG.PullbackUnitGenerators

/-! ### The pullback-unit sections of `f^*F` -/

open DCAG.SheafOfModules

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (F : SheafOfModules.{u} (structureSheafRing Y))

/-- The section `η(s)` of `f^*F` over `f⁻¹V` attached to a section `s` of `F` over `V`, by the
unit of the adjunction `f^* ⊣ f_*`. -/
noncomputable def pullbackUnitSection (V : (Opens Y.carrier)ᵒᵖ) (s : F.val.obj V) :
    ((modulePullback f).obj F).val.obj ((opensMap f).op.obj V) :=
  ((modulePullbackPushforwardAdjunction f).unit.app F).val.app V s

/-- The family of all restrictions of pullback-unit sections of `f^*F`. -/
def unitSections (W : (Opens X.carrier)ᵒᵖ) :
    Set (((modulePullback f).obj F).val.obj W) :=
  {x | ∃ (V : (Opens Y.carrier)ᵒᵖ) (g : (opensMap f).op.obj V ⟶ W) (s : F.val.obj V),
    ((modulePullback f).obj F).val.map g (pullbackUnitSection f F V s) = x}

/-- A pullback-unit section belongs to the family. -/
theorem pullbackUnitSection_mem_unitSections (V : (Opens Y.carrier)ᵒᵖ) (s : F.val.obj V) :
    pullbackUnitSection f F V s ∈ unitSections f F ((opensMap f).op.obj V) :=
  ⟨V, 𝟙 _, s, ConcreteCategory.congr_hom (((modulePullback f).obj F).val.map_id _) _⟩

/-- The pullback-unit section of a restricted section is the restriction of the pullback-unit
section: this is naturality of the unit of `f^* ⊣ f_*`. -/
theorem pullbackUnitSection_naturality {V V' : (Opens Y.carrier)ᵒᵖ} (g : V ⟶ V')
    (s : F.val.obj V) :
    pullbackUnitSection f F V' (F.val.map g s) =
      ((modulePullback f).obj F).val.map ((opensMap f).op.map g) (pullbackUnitSection f F V s) :=
  have h : ((modulePullback f ⋙ modulePushforward f).obj F).val.map g
        (((modulePullbackPushforwardAdjunction f).unit.app F).val.app V s) =
      ((modulePullback f).obj F).val.map ((opensMap f).op.map g)
        (pullbackUnitSection f F V s) := rfl
  (PresheafOfModules.naturality_apply
    ((modulePullbackPushforwardAdjunction f).unit.app F).val g s).trans h

/-- The pullback-unit section of a sum is the sum of the pullback-unit sections. -/
theorem pullbackUnitSection_add (V : (Opens Y.carrier)ᵒᵖ) (s s' : F.val.obj V) :
    pullbackUnitSection f F V (s + s') =
      pullbackUnitSection f F V s + pullbackUnitSection f F V s' :=
  map_add _ s s'

/-- A restriction of a member of the family is a member of the family. -/
theorem map_mem_unitSections {W W' : (Opens X.carrier)ᵒᵖ} (i : W ⟶ W')
    {x : ((modulePullback f).obj F).val.obj W} (hx : x ∈ unitSections f F W) :
    ((modulePullback f).obj F).val.map i x ∈ unitSections f F W' := by
  obtain ⟨V, g, s, rfl⟩ := hx
  exact ⟨V, g ≫ i, s, ((modulePullback f).obj F).val.map_comp_apply g i _⟩

/-- A pullback-unit section restricted along an inverse image is again a pullback-unit section, of
the restricted section. -/
theorem exists_pullbackUnitSection_restrict {V V₀ : (Opens Y.carrier)ᵒᵖ} (h : V ⟶ V₀)
    (s : F.val.obj V) :
    ∃ s₀ : F.val.obj V₀, pullbackUnitSection f F V₀ s₀ =
      ((modulePullback f).obj F).val.map ((opensMap f).op.map h)
        (pullbackUnitSection f F V s) :=
  ⟨F.val.map h s, pullbackUnitSection_naturality f F h s⟩

/-- The family of pullback-unit sections is closed under addition. -/
theorem add_mem_unitSections {W : (Opens X.carrier)ᵒᵖ}
    {x y : ((modulePullback f).obj F).val.obj W} (hx : x ∈ unitSections f F W)
    (hy : y ∈ unitSections f F W) : x + y ∈ unitSections f F W := by
  obtain ⟨V, g, s, rfl⟩ := hx
  obtain ⟨V', g', s', rfl⟩ := hy
  have hle : W.unop ≤ (opensMap f).obj (V.unop ⊓ V'.unop) :=
    fun p hp => ⟨leOfHom g.unop hp, leOfHom g'.unop hp⟩
  obtain ⟨s₀, hs₀⟩ := exists_pullbackUnitSection_restrict f F (V := V)
    (V₀ := op (V.unop ⊓ V'.unop)) (homOfLE inf_le_left).op s
  obtain ⟨s₁, hs₁⟩ := exists_pullbackUnitSection_restrict f F (V := V')
    (V₀ := op (V.unop ⊓ V'.unop)) (homOfLE inf_le_right).op s'
  have hg : g = (opensMap f).op.map (homOfLE (inf_le_left (a := V.unop) (b := V'.unop))).op ≫
      (homOfLE hle).op := Subsingleton.elim _ _
  have hg' : g' = (opensMap f).op.map (homOfLE (inf_le_right (a := V.unop) (b := V'.unop))).op ≫
      (homOfLE hle).op := Subsingleton.elim _ _
  refine ⟨op (V.unop ⊓ V'.unop), (homOfLE hle).op, s₀ + s₁, ?_⟩
  refine (congrArg _ (pullbackUnitSection_add ..)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · rw [hs₀, hg]
    exact (PresheafOfModules.map_comp_apply ..).symm
  · rw [hs₁, hg']
    exact (PresheafOfModules.map_comp_apply ..).symm

/-- The local span of the pullback-unit sections inside `f^*F`. -/
noncomputable abbrev localUnitSpan : ((modulePullback f).obj F).Submodule :=
  localSpan ((modulePullback f).obj F) (unitSections f F)

/-- The adjoint transpose of a morphism out of `f^*F` which kills the local span of the
pullback-unit sections vanishes. -/
theorem unit_comp_map_eq_zero (Z : SheafOfModules.{u} (structureSheafRing X))
    (g : (modulePullback f).obj F ⟶ Z) (hg : (localUnitSpan f F).ι ≫ g = 0) :
    (modulePullbackPushforwardAdjunction f).unit.app F ≫ (modulePushforward f).map g = 0 := by
  ext V s
  exact apply_eq_zero_of_mem_localSpan g hg
    (mem_localSpan (pullbackUnitSection_mem_unitSections f F V s))

/-- The inclusion of the local span of the pullback-unit sections into `f^*F` is an epimorphism. -/
theorem epi_localSpan_ι : Epi (localUnitSpan f F).ι :=
  DCAG.Adjunction.epi_of_unit_comp_map_eq_zero (modulePullbackPushforwardAdjunction f) _
    (unit_comp_map_eq_zero f F)

/-- Every section of `f^*F` is locally a linear combination of restrictions of images of sections of
`F`. -/
theorem spanSieve_mem (W : (Opens X.carrier)ᵒᵖ)
    (x : ((modulePullback f).obj F).val.obj W) :
    spanSieve ((modulePullback f).obj F) (unitSections f F) x ∈
      Opens.grothendieckTopology X.carrier W.unop :=
  let := epi_localSpan_ι f F
  spanSieve_mem_of_epi_ι x

end DCAG.PullbackUnitGenerators

end
