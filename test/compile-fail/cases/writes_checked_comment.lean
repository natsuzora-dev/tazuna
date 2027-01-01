-- A check in a block comment, which a search of the source for the check's line took for one.
import Tazuna.Trust

/-
#check_tazuna_writes Main
-/

-- refused no module this one imports passes #check_tazuna_writes Main
#tazuna_writes_checked Main
