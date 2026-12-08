-- A root whose `main` an imported module defines, which a check that took only the root's own `main` let through.
import Fake.MainRoot
import Tazuna.Trust

-- refused main reaches IO.FS.removeFile
#check_tazuna_writes Fake.MainRoot
