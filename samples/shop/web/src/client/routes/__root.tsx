import { type QueryClient, useMutation, useQuery, useQueryClient } from "@tanstack/react-query";
import { createRootRouteWithContext, Link, Outlet } from "@tanstack/react-router";
import { ShoppingBag } from "lucide-react";
import { Badge } from "@/components/ui/badge";
import { Button } from "@/components/ui/button";
import { body, sessionApi } from "../api.ts";

export const Route = createRootRouteWithContext<{ queryClient: QueryClient }>()({ component: Root });

const navLink =
  "rounded-md px-3 py-1.5 text-sm font-medium text-muted-foreground transition-colors hover:text-foreground data-[status=active]:bg-muted data-[status=active]:text-foreground";

function Root() {
  const queryClient = useQueryClient();
  const session = useQuery({ queryKey: ["session"], queryFn: () => sessionApi.index.$get().then(body) });
  const signIn = useMutation({
    mutationFn: (role: "customer" | "staff") => sessionApi.index.$put({ json: { role } }).then(body),
    onSuccess: () => queryClient.invalidateQueries(),
  });
  const role = session.data?.role;

  return (
    <div className="min-h-svh bg-muted/40">
      <header className="sticky top-0 z-10 border-b bg-background/80 backdrop-blur">
        <div className="mx-auto flex max-w-5xl flex-wrap items-center justify-between gap-3 px-4 py-3">
          <div className="flex items-center gap-4">
            <ShoppingBag className="size-5" aria-hidden />
            <nav className="flex gap-1">
              <Link to="/" activeOptions={{ exact: true }} className={navLink}>
                Shop
              </Link>
              <Link to="/staff" className={navLink}>
                Staff
              </Link>
            </nav>
          </div>
          <div className="flex flex-wrap items-center gap-2">
            <Badge variant={role ? "secondary" : "outline"}>{role ? `Signed in as ${role}` : "Not signed in"}</Badge>
            <Button
              variant="outline"
              size="sm"
              onClick={() => signIn.mutate("customer")}
              disabled={role === "customer"}
            >
              Sign in as customer
            </Button>
            <Button variant="outline" size="sm" onClick={() => signIn.mutate("staff")} disabled={role === "staff"}>
              Sign in as staff
            </Button>
          </div>
        </div>
      </header>
      <main className="mx-auto max-w-5xl px-4 py-8">
        <Outlet />
      </main>
    </div>
  );
}
