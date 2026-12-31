/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkTransportedStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.ModuleTransport
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.RingTransport
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# The stalk of a sheaf of modules and its sheaf of sets

## References

* [Stacks Project, Tag 04EH](https://stacks.math.columbia.edu/tag/04EH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace DCAG.Sheaves.StalkTransport

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (Φ : J.Point.{w}) (R : Sheaf J RingCat.{w})

/-- The map from the stalk of the sheaf of sets of a sheaf of rings to its stalk. -/
def ringStalkComparison :
    (Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf R) →
      (Φ.presheafFiber (A := RingCat.{w})).obj R.obj :=
  (Φ.presheafFiberCompIso (forget RingCat.{w})).hom.app R.obj

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- `ringStalkComparison` takes germs to germs. -/
lemma ringStalkComparison_germ (U : C) (x : Φ.fiber.obj U)
    (s : (Sheaf.ringSheaf R).obj.obj (op U)) :
    ringStalkComparison Φ R (Φ.toPresheafFiber U x (Sheaf.ringSheaf R).obj s) =
      Φ.toPresheafFiber U x R.obj s :=
  ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_presheafFiberCompIso_hom_app (F := forget RingCat.{w}) U x R.obj) s

variable (G : SheafOfModules.{w} R)

/-- The map from the stalk of the sheaf of sets of a sheaf of modules to its stalk. -/
def moduleStalkComparison :
    (Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf R G) →
      (DCAG.sheafModuleFiber Φ R).obj G :=
  (Φ.presheafFiberCompIso (forget AddCommGrpCat.{w})).hom.app G.val.presheaf

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- `moduleStalkComparison` takes germs to germs. -/
lemma moduleStalkComparison_germ (U : C) (x : Φ.fiber.obj U)
    (s : (Sheaf.moduleSheaf R G).obj.obj (op U)) :
    moduleStalkComparison Φ R G (Φ.toPresheafFiber U x (Sheaf.moduleSheaf R G).obj s) =
      DCAG.toPresheafModuleFiber Φ G.val U x s :=
  ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_presheafFiberCompIso_hom_app (F := forget AddCommGrpCat.{w})
      U x G.val.presheaf) s

/-- Two germs of sheaves of sets `X` and `Y` are the projections of the germ of a section of `X ×
Y`. -/
private lemma exists_germ_prodObjMk {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {J : GrothendieckTopology C}
    (Φ : J.Point.{w}) {X Y : Sheaf J (Type w)}
    (a : (Φ.sheafFiber (A := Type w)).obj X) (b : (Φ.sheafFiber (A := Type w)).obj Y) :
    ∃ (U : C) (x : Φ.fiber.obj U) (p : (X ⨯ Y).obj.obj (op U)),
      a = Φ.toPresheafFiber U x X.obj ((prod.fst : X ⨯ Y ⟶ _).hom.app (op U) p) ∧
      b = Φ.toPresheafFiber U x Y.obj ((prod.snd : X ⨯ Y ⟶ _).hom.app (op U) p) ∧
      ∀ (Z : Sheaf J (Type w)) (f : X ⨯ Y ⟶ Z),
        (Φ.sheafFiber (A := Type w)).map f
            (Functor.prodObjMk (P := Φ.sheafFiber (A := Type w)) a b) =
          Φ.toPresheafFiber U x Z.obj (f.hom.app (op U) p) := by
  obtain ⟨U, x, p, hp⟩ := Φ.toPresheafFiber_jointly_surjective (P := (X ⨯ Y).obj)
    (Functor.prodObjMk (P := Φ.sheafFiber (A := Type w)) a b)
  have h (Z : Sheaf J (Type w)) (f : X ⨯ Y ⟶ Z) :
      (Φ.sheafFiber (A := Type w)).map f
          (Functor.prodObjMk (P := Φ.sheafFiber (A := Type w)) a b) =
        Φ.toPresheafFiber U x Z.obj (f.hom.app (op U) p) := by
    rw [← hp]
    exact Φ.toPresheafFiber_naturality_apply f.hom U x p
  exact ⟨U, x, p, by rw [← h, Functor.map_fst_prodObjMk], by rw [← h, Functor.map_snd_prodObjMk],
    h⟩

/-- `moduleStalkComparison` respects the multiplication by scalars. -/
lemma moduleStalkComparison_moduleSMulObj
    (r : (Φ.sheafFiber (A := Type w)).obj (Sheaf.ringSheaf R))
    (m : (Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf R G)) :
    moduleStalkComparison Φ R G
        (Sheaf.moduleSMulObj R G (Φ.sheafFiber (A := Type w)) r m) =
      ringStalkComparison Φ R r • moduleStalkComparison Φ R G m := by
  obtain ⟨U, x, p, hr, hm, h⟩ := exists_germ_prodObjMk Φ r m
  rw [Sheaf.moduleSMulObj, h, hr, hm, ringStalkComparison_germ, moduleStalkComparison_germ,
    moduleStalkComparison_germ]
  exact DCAG.toPresheafModuleFiber_smul Φ G.val U x _ _

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- `moduleStalkComparison` respects the addition. -/
lemma moduleStalkComparison_moduleAddObj
    (m n : (Φ.sheafFiber (A := Type w)).obj (Sheaf.moduleSheaf R G)) :
    moduleStalkComparison Φ R G
        (Sheaf.moduleAddObj R G (Φ.sheafFiber (A := Type w)) m n) =
      moduleStalkComparison Φ R G m + moduleStalkComparison Φ R G n := by
  obtain ⟨U, x, p, hm, hn, h⟩ := exists_germ_prodObjMk Φ m n
  rw [Sheaf.moduleAddObj, h, hm, hn, moduleStalkComparison_germ, moduleStalkComparison_germ,
    moduleStalkComparison_germ]
  exact map_add (DCAG.toPresheafModuleFiber Φ G.val U x) _ _

end DCAG.Sheaves.StalkTransport

end
