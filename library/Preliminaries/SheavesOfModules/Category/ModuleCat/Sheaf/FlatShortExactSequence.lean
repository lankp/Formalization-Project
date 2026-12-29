/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatShortExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Problem Description

Let `(X, O_X)` be a ringed space (a topological space `X` equipped with a sheaf of
commutative rings `O_X`). All modules below are sheaves of `O_X`-modules.

## Main Definitions

* (Stalk) For a sheaf of `O_X`-modules `F` and a point `x`, the stalk `F_x` is the
  colimit `colim_{x in U} F(U)` over open neighborhoods `U` of `x`. It is a module over
  the local ring `O_{X,x}` (the stalk of the structure sheaf).

* (Flat module over a ring) A module `M` over a commutative ring `R` is flat if the
  functor `N |-> N tensor_R M` is exact (equivalently, preserves injections).

* (Flat sheaf of modules) A sheaf of `O_X`-modules `F` is flat if for every point `x`,
  the stalk `F_x` is a flat module over the local ring `O_{X,x}`.

## Main Statements

Let `0 -> F_2 -> F_1 -> F_0 -> 0` be a short exact sequence of `O_X`-modules.

* Statement 1 (Extension of flat modules is flat). If `F_2` and `F_0` are flat, then
  `F_1` is flat.

* Statement 2 (Kernel of an epimorphism of flat modules is flat). If `F_1` and `F_0`
  are flat, then `F_2` is flat.

This is Stacks project Tag 05NK.

## Formalization notes

* A ringed space is modeled by Mathlib's bundled `AlgebraicGeometry.RingedSpace`:
  a topological space `X = X.carrier` together with a sheaf `O_X = X.presheaf` of commutative rings
  (`X.IsSheaf`).

* The structure sheaf, viewed as a sheaf of (possibly noncommutative) rings via the
  forgetful functor `CommRingCat ⥤ RingCat`, is `structureSheafRing X`, a genuine
  `CategoryTheory.Sheaf` for the open-cover Grothendieck topology on `X`.  Sheaves of
  `O_X`-modules are then modeled by Mathlib's `SheafOfModules (structureSheafRing X)`, which is an
  abelian category.  In particular a *short exact sequence of sheaves of `O_X`-modules* is
  encoded by the standard categorical notion `CategoryTheory.ShortComplex.ShortExact` in
  this abelian category of sheaves (not merely presheaf/sectionwise exactness): this is the
  faithful notion of exactness of sheaves of modules.

* The stalk of the structure sheaf at `x` is the local ring `O_{X,x} = X.presheaf.stalk x`
  (`IsLocalRing` holds for it), and the stalk of (the underlying abelian-group presheaf of)
  `F` at `x` is the colimit `F_x = (toAbPresheaf F).stalk x` in `Ab`.

* The canonical `O_{X,x}`-module structure on `F_x` is the unique module structure for
  which all germ maps `F(U) → F_x` are semilinear over the germ ring maps
  `O_X(U) → O_{X,x}` (this is exactly the standard description of the stalk
  `colim_{x ∈ U} O_{X,x} ⊗_{O_X(U)} F(U)`).  This compatibility is recorded by the
  predicate `GermCompatible`; since the germ maps are jointly surjective, such a structure
  is unique, and it always exists.  Existence and uniqueness are stated as the correctness
  theorems `germCompatibleModule_exists` and `germCompatibleModule_unique`, so that the
  definition of flatness below refers to *the* canonical stalk module structure.

* Flatness of `F` (`IsFlat F`) says: for every point `x` and every germ-compatible
  `O_{X,x}`-module structure on `F_x`, that module is flat over `O_{X,x}`.  By
  `germCompatibleModule_exists` this quantification is non-vacuous, and by
  `germCompatibleModule_unique` it pins down flatness of the single canonical stalk module,
  matching the informal definition "the stalk `F_x` is a flat `O_{X,x}`-module".
-/

/-!
## Implementation notes

The `stacks` Mathlib build ships `sorryAx`-tainted *instances* for the colimit-preservation /
right-exactness of `SheafOfModules.toSheaf` and of the
sheaf stalk functor `TopCat.Sheaf.forget ⋙ stalkFunctor` (they route through the unproved
`HasSheafify` / `HasColimits (TopCat.Sheaf AddCommGrpCat …)` instances).  We rebuild both
facts cleanly: `toSheaf`'s right-exactness is laundered through the *left adjoint*
`PresheafOfModules.sheafification` (clean colimit preservation) via `sheafificationNatIso`
and `sheafificationCompToSheaf` (see `toSheafColim`), and the sheaf stalk functor is the
left adjoint `stalkSkyscraperSheafAdjunction` (see `forgetStalkColim`).  These clean
witnesses are fed *explicitly* into the composite (`compPFC`) so that typeclass search never
re-substitutes the tainted global instances.
-/

open CategoryTheory TopologicalSpace Limits

namespace DCAG.SheafOfModules.FlatShortExact

universe u

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- **Helper (clean colimit transfer through a preserved functor).**  If `F` preserves the
colimit of `K`, and `F ⋙ G` preserves the colimit of `K`, then `G` preserves the colimit of
`K ⋙ F`.  (The colimit cocone of `K ⋙ F` is `F.mapCocone (colimit.cocone K)`, and `G` maps
it to `(F ⋙ G).mapCocone (colimit.cocone K)`, a colimit by hypothesis.)  Used to launder the
right-exactness of `SheafOfModules.toSheaf` through the (clean) sheafification left adjoint. -/
theorem presComp' {C D E : Type*} [Category C] [Category D] [Category E]
    {Jc : Type*} [Category Jc] (K : Jc ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    [Limits.HasColimit K] (h1 : Limits.PreservesColimit K F)
    (h2 : Limits.PreservesColimit K (F ⋙ G)) :
    Limits.PreservesColimit (K ⋙ F) G :=
  Limits.preservesColimit_of_preserves_colimit_cocone
    (@Limits.isColimitOfPreserves _ _ _ _ _ _ _ F _ (Limits.colimit.isColimit K) h1)
    (@Limits.isColimitOfPreserves _ _ _ _ _ _ _ (F ⋙ G) _ (Limits.colimit.isColimit K) h2)

/-- **`SheafOfModules.toSheaf` preserves finite colimits.**  In this `stacks` Mathlib build the
global instance for this fact is `sorryAx`-tainted (it routes through the
unproved `HasSheafify` colimit-preservation instances).  We rebuild it cleanly: `toSheaf` is
naturally isomorphic to `forget ⋙ toPresheaf ⋙ presheafToSheaf` (via `sheafificationNatIso`),
and right-exactness is laundered through the *left adjoint* `PresheafOfModules.sheafification`
(whose colimit preservation is clean as a left adjoint) together with the clean natural
isomorphism `sheafificationCompToSheaf` and the clean finite-colimit preservation of
`PresheafOfModules.toPresheaf` and of `presheafToSheaf` (obtained from the clean
`sheafificationAdjunction`, not from the tainted global instance). -/
theorem toSheafColim (X : AlgebraicGeometry.RingedSpace.{u, u}) :
    Limits.PreservesFiniteColimits
      (SheafOfModules.toSheaf.{u, u, u, u} (structureSheafRing X)) := by
  let Fsh := PresheafOfModules.sheafification (𝟙 (structureSheafRing X).obj)
  let adjSh : Fsh ⊣ _ := PresheafOfModules.sheafificationAdjunction (𝟙 (structureSheafRing X).obj)
  let counitIso := asIso adjSh.counit
  have hFT : Limits.PreservesFiniteColimits
      (Fsh ⋙ SheafOfModules.toSheaf (structureSheafRing X)) := by
    let hpts : Limits.PreservesFiniteColimits
        (presheafToSheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}) := by
      let : Limits.PreservesColimitsOfSize.{u, u}
          (presheafToSheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}) :=
        (sheafificationAdjunction (Opens.grothendieckTopology X.carrier)
          AddCommGrpCat.{u}).leftAdjoint_preservesColimits
      exact Limits.PreservesColimitsOfSize.preservesFiniteColimits _
    let htp : Limits.PreservesFiniteColimits
        (PresheafOfModules.toPresheaf (structureSheafRing X).obj) :=
      inferInstance
    let : Limits.PreservesFiniteColimits (PresheafOfModules.toPresheaf (structureSheafRing X).obj ⋙
        presheafToSheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}) :=
      Limits.comp_preservesFiniteColimits _ _
    exact Limits.preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 (structureSheafRing X).obj)).symm
  let : Limits.PreservesColimitsOfSize.{0, 0} Fsh := adjSh.leftAdjoint_preservesColimits
  refine ⟨fun {J} _ _ => ⟨fun {K₂} => ?_⟩⟩
  let Gsh := SheafOfModules.forget (structureSheafRing X) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureSheafRing X).obj)
  have e : (K₂ ⋙ Gsh) ⋙ Fsh ≅ K₂ :=
    NatIso.ofComponents (fun j => counitIso.app (K₂.obj j))
      (fun f => counitIso.hom.naturality (K₂.map f))
  have h1 : Limits.PreservesColimit (K₂ ⋙ Gsh) Fsh := inferInstance
  have h2 : Limits.PreservesColimit (K₂ ⋙ Gsh)
      (Fsh ⋙ SheafOfModules.toSheaf (structureSheafRing X)) :=
    (hFT.preservesFiniteColimits J).preservesColimit
  have hpc : Limits.PreservesColimit ((K₂ ⋙ Gsh) ⋙ Fsh)
      (SheafOfModules.toSheaf (structureSheafRing X)) :=
    presComp' (K₂ ⋙ Gsh) Fsh (SheafOfModules.toSheaf (structureSheafRing X)) h1 h2
  exact Limits.preservesColimit_of_iso_diagram _ e

/-- Composition of finite-colimit-preserving functors, taking the two preservation facts as
*explicit* arguments.  This is essential to avoid typeclass search silently substituting the
`sorryAx`-tainted global colimit-preservation instance for `SheafOfModules.toSheaf` / the
sheaf stalk functor: we feed the clean witnesses (`toSheafColim`, `forgetStalkColim`) directly. -/
theorem compPFC {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E)
    (hF : Limits.PreservesFiniteColimits F) (hG : Limits.PreservesFiniteColimits G) :
    Limits.PreservesFiniteColimits (F ⋙ G) :=
  @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ F G hF hG

/-- **The sheaf stalk functor `forget ⋙ stalkFunctor` preserves finite colimits.**
The global instance for this is `sorryAx`-tainted (it routes through the unproved
`HasColimits (TopCat.Sheaf AddCommGrpCat …)`).  We rebuild it cleanly: the sheaf stalk
functor is the *left adjoint* `stalkSkyscraperSheafAdjunction` (right adjoint = skyscraper
sheaf), hence preserves all colimits; `AddCommGrpCat` has the required colimits/terminal
object cleanly. -/
theorem forgetStalkColim (x : X.carrier) :
    Limits.PreservesFiniteColimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by
  classical
  let : Limits.PreservesColimitsOfSize.{0, 0}
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
    (stalkSkyscraperSheafAdjunction x).leftAdjoint_preservesColimits
  exact Limits.PreservesColimitsOfSize.preservesFiniteColimits _

/-- The underlying presheaf of abelian groups of a sheaf of `O_X`-modules, as a
`TopCat.Presheaf Ab X.carrier`. -/
noncomputable def toAbPresheaf (F : SheafOfModules (structureSheafRing X)) :
    TopCat.Presheaf Ab X.carrier :=
  (PresheafOfModules.toPresheaf (structureSheafRing X).obj).obj F.val

/-- The stalk `F_x` of `F` at `x`, as an abelian group (the colimit
`colim_{x ∈ U} F(U)` of the sections over open neighbourhoods of `x`). -/
noncomputable def abStalk (F : SheafOfModules (structureSheafRing X)) (x : X.carrier) : Ab :=
  (toAbPresheaf F).stalk x

/- ===========================================================================
   ALGEBRA LAYER.  Pure module theory over a commutative ring `R`: the two
   "two-out-of-three" flatness facts for a short exact sequence of `R`-modules.
   These are NOT in Mathlib (the `Module.Flat` ↔ `Tor` bridge is an explicit
   Mathlib TODO), so they are proved here by hand from the tensor-exactness
   characterisation `Module.Flat.iff_rTensor_exact` / `iff_rTensor_injective'`.
   They are stated on bare `R`-modules with a `Function.Exact` short exact
   sequence, which is the convenient interface for the stalkwise reduction. -/

/- ===========================================================================
   BRIDGE LAYER.  Transport a short exact sequence of sheaves of modules to a
   short exact sequence of the stalk `O_{X,x}`-modules, and relate the abstract
   `IsFlat` predicate to flatness of the canonical stalk module.  This rests on
   exactness of the stalk functor (`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`),
   the canonical stalk module structure (`PresheafOfModules.instModule…`) and
   germ-semilinearity (`PresheafOfModules.germ_smul`). -/

/-- The canonical germ-compatible `O_{X,x}`-module structure on the stalk
`F_x = (toAbPresheaf F).stalk x`, supplied by Mathlib's stalk-module instance for
presheaves of modules (`PresheafOfModules.instModule…CommRingCat`).  We package
it as a `def` so the bridge and main theorems can name *the* canonical structure.

INFORMAL/CONSTRUCTION.  `F.val : PresheafOfModules ((structureSheafRing X).obj)` where
`(structureSheafRing X).obj = X.presheaf ⋙ forget₂ CommRingCat RingCat`.  Mathlib endows
`F.val.presheaf.stalk x` with a `Module (X.presheaf.stalk x)`-structure.  The
abelian group `abStalk F x = (toAbPresheaf F).stalk x` is, up to the
`Ab = AddCommGrpCat` and `toPresheaf`/`.presheaf` identifications, the same
object, so the instance transports along that identification. -/
@[reducible] noncomputable def stalkModule (F : SheafOfModules (structureSheafRing X))
    (x : X.carrier) :
    Module (X.presheaf.stalk x) (abStalk F x) := by
  -- `infer_instance` after unfolding `abStalk`/`toAbPresheaf` to expose
  -- `F.val.presheaf.stalk x` and bridging `Ab`/`AddCommGrpCat`,
  -- `PresheafOfModules.toPresheaf … .obj F.val` vs `F.val.presheaf`.
  -- The relevant Mathlib instance is
  -- `PresheafOfModules.instModule…CommRingCat` from `Mathlib.Algebra.Category.ModuleCat.Stalk`.
  exact PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- The `O_{X,x}`-linear stalk map induced by a morphism `φ : F ⟶ G` of sheaves of
`O_X`-modules.  Its underlying additive map is the image of `φ` under the (additive)
stalk functor on the underlying presheaves of abelian groups; linearity over the
local ring `O_{X,x}` follows from semilinearity of the germ maps
(`PresheafOfModules.germ_smul`) together with naturality of germs under the stalk
functor (`TopCat.Presheaf.stalkFunctor_map_germ_apply`). -/
@[ega "0 3.1.6" "special case"]
noncomputable def stalkLinearMap {F G : SheafOfModules (structureSheafRing X)} (φ : F ⟶ G)
    (x : X.carrier) :
    letI := stalkModule F x; letI := stalkModule G x;
    (abStalk F x) →ₗ[X.presheaf.stalk x] (abStalk G x) :=
  letI := stalkModule F x; letI := stalkModule G x;
  { toFun := fun s => (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor Ab x).map
        ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map φ.val))) s
    map_add' := by intro a b; exact map_add _ _ _
    map_smul' := by
      intro ρ s
      simp only [RingHom.id_apply]
      obtain ⟨Ur, hxr, r, hr⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf ρ
      obtain ⟨Um, hxm, m, hm⟩ := TopCat.Presheaf.exists_germ_eq (toAbPresheaf F) s
      set U : Opens X.carrier := Ur ⊓ Um with hU
      have hxU : x ∈ U := ⟨hxr, hxm⟩
      have iUr : U ⟶ Ur := homOfLE inf_le_left
      have iUm : U ⟶ Um := homOfLE inf_le_right
      set r' : X.presheaf.obj (Opposite.op U) :=
        (ConcreteCategory.hom (X.presheaf.map iUr.op)) r with hr'
      set m' : F.val.obj (Opposite.op U) :=
        (ConcreteCategory.hom ((toAbPresheaf F).map iUm.op)) m with hm'
      have hgr : (ConcreteCategory.hom (X.presheaf.germ U x hxU)) r' = ρ := by
        rw [hr', TopCat.Presheaf.germ_res_apply]; exact hr
      have hgm : (ConcreteCategory.hom ((toAbPresheaf F).germ U x hxU)) m' = s := by
        rw [hm', TopCat.Presheaf.germ_res_apply]; exact hm
      set Φ := (TopCat.Presheaf.stalkFunctor Ab x).map
        ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map φ.val) with hΦ
      have eF : ρ • s = (ConcreteCategory.hom ((toAbPresheaf F).germ U x hxU))
          ((show (structureSheafRing X).obj.obj (Opposite.op U) from r') • m') := by
        rw [← hgr, ← hgm]
        exact (PresheafOfModules.germ_smul F.val x U hxU r' m').symm
      have nat : ∀ (t : F.val.obj (Opposite.op U)),
          (ConcreteCategory.hom Φ) ((ConcreteCategory.hom ((toAbPresheaf F).germ U x hxU)) t)
            = (ConcreteCategory.hom ((toAbPresheaf G).germ U x hxU))
                ((ConcreteCategory.hom (φ.val.app (Opposite.op U))) t) := by
        intro t
        exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
          ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map φ.val) t
      have lin : (ConcreteCategory.hom (φ.val.app (Opposite.op U)))
          ((show (structureSheafRing X).obj.obj (Opposite.op U) from r') • m')
          = (show (structureSheafRing X).obj.obj (Opposite.op U) from r')
              • (ConcreteCategory.hom (φ.val.app (Opposite.op U))) m' :=
        map_smul _ _ _
      have eG := PresheafOfModules.germ_smul G.val x U hxU r'
          ((ConcreteCategory.hom (φ.val.app (Opposite.op U))) m')
      rw [eF, nat, lin]
      erw [eG, hgr, ← nat, hgm] }

/-- The additive stalk functor at `x` on sheaves of `O_X`-modules: take the underlying
sheaf of abelian groups (`SheafOfModules.toSheaf`), forget to a presheaf, and take the
stalk at `x`.  This composite is exact (each factor preserves finite limits and
colimits), which provides the abelian-group short exact sequence of stalks. -/
noncomputable def stalkF (x : X.carrier) :
    SheafOfModules (structureSheafRing X) ⥤ Ab :=
  SheafOfModules.toSheaf (structureSheafRing X) ⋙
    (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)

/-- **Stalk short-exactness bridge.**  A short exact sequence `S` of sheaves of
`O_X`-modules induces, at every point `x`, a short exact sequence of the canonical
stalk `O_{X,x}`-modules: there are `O_{X,x}`-linear maps
`f : (S.X₁)_x → (S.X₂)_x` and `g : (S.X₂)_x → (S.X₃)_x` with `f` injective,
`g` surjective, and exactness at the middle, where each stalk carries its canonical
`stalkModule` structure.

INFORMAL PROOF (rigorous).  The maps are the stalks of `S.f` and `S.g`, i.e. the
images under the (additive) stalk functor `stalkFunctor Ab x ∘ (forget)`.  They
are `O_{X,x}`-linear because the germ maps are semilinear (`germ_smul`) and the
stalk module structure is defined exactly so germ maps are linear; concretely the
stalk of a `SheafOfModules` morphism is `O_{X,x}`-linear via the colimit module
structure (`CategoryTheory.Limits.IsColimit.ι_smul`).  Exactness of the resulting
sequence of abelian groups is the exactness of the stalk functor on the short
exact sequence `S`: applying `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact` to
the image of `S` under `SheafOfModules.toSheaf` (a sheaf of abelian groups, whose
underlying presheaf is `toAbPresheaf`), the short complex `S.map (forget ∘
stalkFunctor x)` is exact for every `x`; together with `hS.mono_f`/`hS.epi_g`
(monos/epis of sheaves are detected on stalks, `stalkFunctor_preserves_mono` and
the colimit-of-epis fact) this gives `f` injective and `g` surjective.  Reading
this exact `ShortComplex (Ab)` elementwise via
`ShortExact.moduleCat_exact_iff_function_exact`-style bridges yields
`Function.Exact f g`.

SANITY CHECK PASSED: this is the standard fact that the stalk functor on sheaves
of modules is exact (Stacks; Mathlib `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`
provides the abelian-group exactness, the module structure/linearity is the
canonical colimit one).  Orientation matches `S`: `f` from the stalk of `S.f`
(injective), `g` from the stalk of `S.g` (surjective). -/
theorem stalkShortExact
    (S : ShortComplex (SheafOfModules (structureSheafRing X)))
    (hS : S.ShortExact) (x : X.carrier) :
    ∃ (f : letI := stalkModule S.X₁ x; letI := stalkModule S.X₂ x;
          (abStalk S.X₁ x) →ₗ[X.presheaf.stalk x] (abStalk S.X₂ x))
      (g : letI := stalkModule S.X₂ x; letI := stalkModule S.X₃ x;
          (abStalk S.X₂ x) →ₗ[X.presheaf.stalk x] (abStalk S.X₃ x)),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  -- Construct `f, g` as the stalks of `S.f, S.g` and prove linearity + the SES
  -- via exactness of the stalk functor (see informal proof above).
  let := stalkModule S.X₁ x
  let := stalkModule S.X₂ x
  let := stalkModule S.X₃ x
  have : (SheafOfModules.toSheaf (structureSheafRing X)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have i1 : PreservesFiniteLimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
          :=
    inferInstance
  -- Clean colimit preservation of the sheaf stalk functor (the global instance is tainted).
  have i2 : PreservesFiniteColimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
          :=
    forgetStalkColim x
  have hpzm_inner : (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).PreservesZeroMorphisms := inferInstance
  have hpl : PreservesFiniteLimits (stalkF x) := by
    unfold stalkF; exact comp_preservesFiniteLimits _ _
  -- Provide the clean `PreservesFiniteColimits (toSheaf …)` and sheaf-stalk colimit
  -- preservation built above, fed EXPLICITLY (via `compPFC`) so that the composite
  -- `stalkF x` colimit-preservation never routes through a tainted global instance.
  have hpc : PreservesFiniteColimits (stalkF x) := by
    unfold stalkF
    exact compPFC (SheafOfModules.toSheaf (structureSheafRing X))
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
      (toSheafColim X) (forgetStalkColim x)
  -- NB: providing both functor args explicitly (rather than `unfold; infer_instance`)
  -- keeps the synthesized `(stalkF x).PreservesZeroMorphisms` term free of the silently
  -- inserted `sorryAx` that `respectTransparency false` would otherwise produce when
  -- folding back the unfolded composite instance.
  have : (stalkF x).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_comp (SheafOfModules.toSheaf (structureSheafRing X))
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
  have hUSE : (S.map (stalkF x)).ShortExact := hS.map_of_exact (stalkF x)
  -- The goal's stalk maps `stalkLinearMap S.f x`, `stalkLinearMap S.g x` have underlying
  -- types `abStalk S.X\u1d62 x`, while the abelian-group SES `hUSE` lives on the types
  -- `(S.map (stalkF x)).X\u1d62 = (stalkF x).obj S.X\u1d62`.  These objects are *equal* (after
  -- unfolding `stalkF`), but under `respectTransparency false` `exact`-ing across the
  -- coercion silently inserts `sorryAx`.  So we bridge explicitly via canonical
  -- `eqToIso` `AddEquiv`s and conjugate every property through them.
  have hobj1 : abStalk S.X₁ x = (stalkF x).obj S.X₁ := by
    unfold stalkF abStalk toAbPresheaf; rfl
  have hobj2 : abStalk S.X₂ x = (stalkF x).obj S.X₂ := by
    unfold stalkF abStalk toAbPresheaf; rfl
  have hobj3 : abStalk S.X₃ x = (stalkF x).obj S.X₃ := by
    unfold stalkF abStalk toAbPresheaf; rfl
  let e₁ : abStalk S.X₁ x ≃+ (S.map (stalkF x)).X₁ :=
    (eqToIso hobj1).addCommGroupIsoToAddEquiv
  let e₂ : abStalk S.X₂ x ≃+ (S.map (stalkF x)).X₂ :=
    (eqToIso hobj2).addCommGroupIsoToAddEquiv
  let e₃ : abStalk S.X₃ x ≃+ (S.map (stalkF x)).X₃ :=
    (eqToIso hobj3).addCommGroupIsoToAddEquiv
  -- Ladder squares: the bridge equivs conjugate the abelian-group maps `(S.map _).f/.g`
  -- to the stalk linear maps `stalkLinearMap S.f/.g x`.  Provable by `rfl` after `ext`.
  have sq1 : ((S.map (stalkF x)).f.hom).comp (e₁ : abStalk S.X₁ x →+ _)
      = (e₂ : abStalk S.X₂ x →+ _).comp (stalkLinearMap S.f x).toAddMonoidHom := by
    ext s
    simp only [e₁, e₂, Iso.addCommGroupIsoToAddEquiv, AddMonoidHom.coe_comp,
      Function.comp_apply, eqToIso.hom]
    rfl
  have sq2 : ((S.map (stalkF x)).g.hom).comp (e₂ : abStalk S.X₂ x →+ _)
      = (e₃ : abStalk S.X₃ x →+ _).comp (stalkLinearMap S.g x).toAddMonoidHom := by
    ext s
    simp only [e₂, e₃, Iso.addCommGroupIsoToAddEquiv, AddMonoidHom.coe_comp,
      Function.comp_apply, eqToIso.hom]
    rfl
  -- Pointwise conjugation identities.
  have hpt1 : ∀ s, e₂ (stalkLinearMap S.f x s) = (S.map (stalkF x)).f.hom (e₁ s) := by
    intro s
    have := DFunLike.congr_fun sq1 s
    simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe] using this.symm
  have hpt2 : ∀ s, e₃ (stalkLinearMap S.g x s) = (S.map (stalkF x)).g.hom (e₂ s) := by
    intro s
    have := DFunLike.congr_fun sq2 s
    simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe] using this.symm
  refine ⟨stalkLinearMap S.f x, stalkLinearMap S.g x, ?_, ?_, ?_⟩
  · -- Injectivity: `stalkLinearMap S.f x = e₂.symm ∘ (S.map _).f ∘ e₁`.
    have hf : Function.Injective ⇑(S.map (stalkF x)).f.hom :=
      (AddCommGrpCat.mono_iff_injective _).mp hUSE.mono_f
    intro a b hab
    have : (S.map (stalkF x)).f.hom (e₁ a) = (S.map (stalkF x)).f.hom (e₁ b) := by
      rw [← hpt1, ← hpt1, hab]
    exact e₁.injective (hf this)
  · -- Exactness via the ladder lemma.
    have hex := (ShortComplex.ab_exact_iff_function_exact (S.map (stalkF x))).mp hUSE.exact
    exact (Function.Exact.iff_of_ladder_addEquiv e₁ e₂ e₃ sq1 sq2).mp hex
  · -- Surjectivity: `stalkLinearMap S.g x = e₃.symm ∘ (S.map _).g ∘ e₂`.
    have hg : Function.Surjective ⇑(S.map (stalkF x)).g.hom :=
      (AddCommGrpCat.epi_iff_surjective _).mp hUSE.epi_g
    intro c
    obtain ⟨b, hb⟩ := hg (e₃ c)
    refine ⟨e₂.symm b, ?_⟩
    apply e₃.injective
    rw [hpt2]
    simp only [AddEquiv.apply_symm_apply, hb]

end DCAG.SheafOfModules.FlatShortExact
