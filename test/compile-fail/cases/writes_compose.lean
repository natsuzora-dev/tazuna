-- A file-changing function composed with `∘`.
import Tazuna.Trust

def bad : String → IO Unit := IO.FS.removeFile ∘ System.FilePath.mk

-- refused bad reaches IO.FS.removeFile
#check_tazuna_writes
