/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/FiniteSingletonFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Preliminaries.CommutativeAlgebra.Localization.UniquePrimeOver
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Preliminaries.Tags.StacksAttribute

/-!
# Finite morphisms with a singleton fibre

Let `f : X ⟶ Y` be a finite morphism of schemes and let `x` be a point of `X` whose fibre
`f ⁻¹' {f x}` is the singleton `{x}`. Such a point behaves as if `f` were a closed immersion
near `x`: every neighbourhood of `x` contains the inverse image of a neighbourhood of `f x`,
the induced map of local rings is finite — and of finite presentation if `f` is — and the
stalk at `x` of a quasi-coherent module agrees with the stalk at `f x` of its pushforward.

## Main results

* `AlgebraicGeometry.exists_open_preimage_le`: a neighbourhood of `f x` whose inverse image
  lies inside a prescribed neighbourhood of `x`.
* `AlgebraicGeometry.exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber`: the
  canonical map from the stalk of the pushforward of a quasi-coherent module to its stalk, with
  scalars restricted along the stalk map, is a linear isomorphism.
* `AlgebraicGeometry.stalk_isomorphic_pushforward_of_finite_singleton_fiber`: the two stalks are
  isomorphic in `ModuleCat`.

## Implementation notes

Neighbourhoods are represented by open subsets containing the specified point, and the fibre
hypothesis is stated on the underlying map of topological spaces. The point of the target is
always taken to be the image `f x` of the chosen source point, so that the auxiliary equality
between the two points disappears from the statements. The local-ring map is the canonical
stalk map `Scheme.Hom.stalkMap`.

For the pushforward statement, the equality of modules in the source is represented by the
canonical map `TopCat.Presheaf.stalkPushforward` being a linear equivalence: the module
structure on the source stalk is restricted from `𝒪_{X,x}` to `𝒪_{Y,f x}` along the stalk
map, and the pushforward is Mathlib's canonical pushforward of modules on schemes.

## References

* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For a finite morphism whose fibre over `y` is the singleton `x`, the inverse image of
some open neighbourhood of `y` is contained in any prescribed open neighbourhood of `x`. -/
@[stacks 05B8 "inverse_image_neighbourhoods"]
lemma exists_open_preimage_le {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (y : Y) (hxy : f x = y) (hfiber : f ⁻¹' {y} = {x})
    (U : X.Opens) (hxU : x ∈ U) :
    ∃ V : Y.Opens, y ∈ V ∧ f ⁻¹ᵁ V ≤ U := by
  subst hxy
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp <| f.isClosedMap.comap_nhds_le
    (by rw [hfiber, nhdsSet_singleton]; exact U.isOpen.mem_nhds hxU)
  obtain ⟨W, hWV, hW, hyW⟩ := mem_nhds_iff.mp hV
  exact ⟨⟨W, hW⟩, hyW, fun z hz => hVU (hWV hz)⟩

section PushforwardStalk

/-- For a finite morphism with a singleton fibre at `x`, the canonical map from the stalk of a
pushforward presheaf of abelian groups to the stalk of the presheaf itself is an isomorphism:
the neighbourhoods of `f x` pulled back to `X` are cofinal among the neighbourhoods of `x`. -/
private lemma stalkPushforward_iso_of_finite_singleton_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hfiber : f ⁻¹' ({f x} : Set Y) = {x})
    (G : TopCat.Presheaf Ab X) :
    IsIso (G.stalkPushforward Ab f.base x) := by
  let H := OpenNhds.map f.base x
  have : H.Initial := by
    rw [Functor.initial_iff_of_isCofiltered]
    constructor
    · intro U
      obtain ⟨V, hyV, hVU⟩ :=
        exists_open_preimage_le f x (f x) rfl hfiber U.1 U.2
      exact ⟨⟨V, hyV⟩, ⟨homOfLE hVU⟩⟩
    · intro d c s s'
      exact ⟨c, 𝟙 _, Subsingleton.elim _ _⟩
  let : H.op.Final := Functor.final_op_of_initial H
  convert! (Functor.Final.colimitIso H.op
    ((OpenNhds.inclusion x).op ⋙ G)).isIso_hom
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦
    (TopCat.Presheaf.stalkPushforward_germ _ f.base G _ x hU).trans ?_
  symm
  exact Limits.colimit.ι_pre ((OpenNhds.inclusion x).op ⋙ G) H.op _

/-- The module structure on a stalk of an `𝒪`-module, read off from the module structure on
the stalks of the underlying presheaf of modules. -/
private noncomputable abbrev stalkModule {Z : Scheme.{u}} (M : Z.Modules) (z : Z) :
    Module ↑(Z.presheaf.stalk z) ↑(M.presheaf.stalk z) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := Z.presheaf) M.val z

/-- The canonical map from a stalk of a pushforward to the corresponding stalk of the original
module carries the germ of a section to the germ of the same section. -/
private lemma germ_stalkPushforward_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules)
    (x : X) (W : Y.Opens) (hW : f x ∈ W)
    (s : Γ((Scheme.Modules.pushforward f).obj F, W)) :
    ConcreteCategory.hom (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x)
        (((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW s) =
      F.presheaf.germ (f ⁻¹ᵁ W) x hW s :=
  ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ Ab f.base F.presheaf W x hW) s

/-- The canonical map from a stalk of a pushforward to the corresponding stalk of the original
module is linear over the local ring of the target: both scalar actions are computed on germs
of sections, where they agree by the definition of the pushforward. -/
private lemma stalkPushforward_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) (x : X) :
    letI := stalkModule F x
    letI := stalkModule ((Scheme.Modules.pushforward f).obj F) (f x)
    letI : Module ↑(Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) :=
      Module.compHom _ (f.stalkMap x).hom
    ∀ (m : ↑(Y.presheaf.stalk (f x)))
      (z : ↑(((Scheme.Modules.pushforward f).obj F).presheaf.stalk (f x))),
      ConcreteCategory.hom (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x) (m • z) =
        m • ConcreteCategory.hom
          (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x) z := by
  let := stalkModule F x
  let := stalkModule ((Scheme.Modules.pushforward f).obj F) (f x)
  let : Module ↑(Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  intro m z
  obtain ⟨U₁, hU₁, ms, hm⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf m
  obtain ⟨U₂, hU₂, zs, hz⟩ := TopCat.Presheaf.exists_germ_eq
    ((Scheme.Modules.pushforward f).obj F).presheaf (x := f x) z
  let W : Y.Opens := U₁ ⊓ U₂
  have hW : f x ∈ W := ⟨hU₁, hU₂⟩
  have hWX : x ∈ f ⁻¹ᵁ W := hW
  let i₁ : W ⟶ U₁ := homOfLE inf_le_left
  let i₂ : W ⟶ U₂ := homOfLE inf_le_right
  have hm' : Y.presheaf.germ W (f x) hW (Y.presheaf.map i₁.op ms) = m := by
    rw [TopCat.Presheaf.germ_res_apply Y.presheaf i₁ (f x) hW ms]; exact hm
  have hz' : ((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW
      (((Scheme.Modules.pushforward f).obj F).presheaf.map i₂.op zs) = z := by
    rw [TopCat.Presheaf.germ_res_apply
      ((Scheme.Modules.pushforward f).obj F).presheaf i₂ (f x) hW zs]
    exact hz
  have hgsG : ∀ (r : Γ(Y, W)) (s : Γ((Scheme.Modules.pushforward f).obj F, W)),
      ((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW (r • s) =
        Y.presheaf.germ W (f x) hW r •
          ((Scheme.Modules.pushforward f).obj F).presheaf.germ W (f x) hW s :=
    fun _ _ => PresheafOfModules.germ_smul _ _ _ _ _ _
  have hgsF : ∀ (r : Γ(X, f ⁻¹ᵁ W)) (s : Γ(F, f ⁻¹ᵁ W)),
      F.presheaf.germ (f ⁻¹ᵁ W) x hWX (r • s) =
        X.presheaf.germ (f ⁻¹ᵁ W) x hWX r • F.presheaf.germ (f ⁻¹ᵁ W) x hWX s :=
    fun _ _ => PresheafOfModules.germ_smul _ _ _ _ _ _
  set r : Γ(Y, W) := Y.presheaf.map i₁.op ms with hr
  set t : Γ((Scheme.Modules.pushforward f).obj F, W) :=
    ((Scheme.Modules.pushforward f).obj F).presheaf.map i₂.op zs with ht
  rw [← hm', ← hz', ← hgsG r t, germ_stalkPushforward_apply,
    germ_stalkPushforward_apply]
  change F.presheaf.germ (f ⁻¹ᵁ W) x hWX (r • t) =
    (f.stalkMap x).hom (Y.presheaf.germ W (f x) hW r) • F.presheaf.germ (f ⁻¹ᵁ W) x hWX t
  rw [Scheme.Hom.germ_stalkMap_apply f W x hW r, ← hgsF (f.app W r) t]
  rfl

/-- Let `f : X ⟶ Y` be finite and suppose that the fibre over `f x` is the singleton `{x}`.
For a quasi-coherent `O_X`-module `F` we have `F_x = (f_* F)_{f x}` as `O_{Y,f x}`-modules:
the canonical map `TopCat.Presheaf.stalkPushforward` from the stalk of `f_* F` at `f x` to the
stalk of `F` at `x` (sending the germ of a section over `V` to the germ of the same section
over `f ⁻¹ V`) is an `O_{Y,f x}`-linear isomorphism, where `O_{Y,f x}` acts on `F_x` through
the stalk map. The statement provides a linear equivalence whose underlying function is this
canonical map. -/
@[stacks 05B8 "pushforward_stalk"]
theorem exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hfiber : f ⁻¹' ({f x} : Set Y) = {x})
    (F : X.Modules) [F.IsQuasicoherent] :
    letI : Module (X.presheaf.stalk x)
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      Module.compHom _ (f.stalkMap x).hom
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) ((Scheme.Modules.pushforward f).obj F).val (f x)
    ∃ e : ↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x)) ≃ₗ[Y.presheaf.stalk (f x)]
        ↑(TopCat.Presheaf.stalk F.val.presheaf x),
      ⇑e = ConcreteCategory.hom
        (TopCat.Presheaf.stalkPushforward Ab f.base F.val.presheaf x) := by
  let := stalkModule F x
  let := stalkModule ((Scheme.Modules.pushforward f).obj F) (f x)
  let : Module ↑(Y.presheaf.stalk (f x)) ↑(F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  let := stalkPushforward_iso_of_finite_singleton_fiber f x hfiber F.presheaf
  let e := asIso (TopCat.Presheaf.stalkPushforward Ab f.base F.presheaf x)
  let lin : ↑(((Scheme.Modules.pushforward f).obj F).presheaf.stalk (f x)) →ₗ[
        Y.presheaf.stalk (f x)] ↑(F.presheaf.stalk x) :=
    { toFun := ConcreteCategory.hom e.hom
      map_add' := map_add (ConcreteCategory.hom e.hom)
      map_smul' := stalkPushforward_smul f F x }
  exact ⟨LinearEquiv.ofBijective lin (ConcreteCategory.bijective_of_isIso e.hom), rfl⟩

/-- Let `f : X ⟶ Y` be finite and suppose that the fibre over `f x` is the
singleton `{x}`. For a quasi-coherent `O_X`-module `F`, its stalk at `x`, viewed
as an `O_{Y,f x}`-module, is isomorphic to the stalk at `f x` of `f_* F`.

This only records that some isomorphism exists; the form of Stacks Tag 05B8 (4) naming the
canonical comparison map is `exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber`. -/
theorem stalk_isomorphic_pushforward_of_finite_singleton_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (hfiber : f ⁻¹' ({f x} : Set Y) = {x})
    (F : X.Modules) [F.IsQuasicoherent] :
    letI : Module (X.presheaf.stalk x)
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk F.val.presheaf x) :=
      Module.compHom _ (f.stalkMap x).hom
    letI : Module (Y.presheaf.stalk (f x))
        ↑(TopCat.Presheaf.stalk
          ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) ((Scheme.Modules.pushforward f).obj F).val (f x)
    Nonempty
      (ModuleCat.of (Y.presheaf.stalk (f x))
          ↑(TopCat.Presheaf.stalk F.val.presheaf x) ≅
        ModuleCat.of (Y.presheaf.stalk (f x))
          ↑(TopCat.Presheaf.stalk
            ((Scheme.Modules.pushforward f).obj F).val.presheaf (f x))) := by
  obtain ⟨e, -⟩ := exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber f x hfiber F
  exact ⟨e.symm.toModuleIso⟩

end PushforwardStalk

end AlgebraicGeometry
