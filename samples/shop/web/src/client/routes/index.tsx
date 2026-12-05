import { useMutation, useQuery } from "@tanstack/react-query";
import { createFileRoute, useNavigate } from "@tanstack/react-router";
import { CircleAlert, Package } from "lucide-react";
import { type FormEvent, useState } from "react";
import { Alert, AlertDescription } from "@/components/ui/alert";
import { Badge } from "@/components/ui/badge";
import { Button } from "@/components/ui/button";
import { Card, CardContent, CardDescription, CardHeader, CardTitle } from "@/components/ui/card";
import { Input } from "@/components/ui/input";
import { Label } from "@/components/ui/label";
import { body, inventoryApi, money, ordersApi } from "../api.ts";

export const Route = createFileRoute("/")({ component: Shop });

function Shop() {
  const navigate = useNavigate();
  const prices = useQuery({ queryKey: ["prices"], queryFn: () => ordersApi.prices.$get().then(body) });
  const [email, setEmail] = useState("");
  const [quantities, setQuantities] = useState<Record<string, number>>({});
  const place = useMutation({
    mutationFn: () => {
      const lines = Object.entries(quantities)
        .filter(([, quantity]) => quantity > 0)
        .map(([sku, quantity]) => ({ sku, quantity }));
      return ordersApi.orders.$post({ json: { email, lines } }).then(body);
    },
    onSuccess: (order) => navigate({ to: "/orders/$orderId", params: { orderId: order.id } }),
  });

  const submit = (event: FormEvent) => {
    event.preventDefault();
    place.mutate();
  };

  return (
    <form onSubmit={submit} className="grid gap-6 lg:grid-cols-[1fr_20rem] lg:items-start">
      <section className="grid gap-4">
        <h1 className="text-2xl font-semibold tracking-tight">Shop</h1>
        {prices.data?.length === 0 && (
          <p className="rounded-xl border border-dashed p-8 text-center text-sm text-muted-foreground">
            No products have a price yet.
          </p>
        )}
        <ul className="grid gap-4 sm:grid-cols-2">
          {prices.data?.map(({ sku, price }) => (
            <li key={sku}>
              <Card>
                <CardHeader>
                  <div className="mb-2 flex size-10 items-center justify-center rounded-lg bg-muted">
                    <Package className="size-5 text-muted-foreground" aria-hidden />
                  </div>
                  <CardTitle>{sku}</CardTitle>
                  <CardDescription className="text-lg font-semibold text-foreground">{money(price)}</CardDescription>
                </CardHeader>
                <CardContent className="flex items-end justify-between gap-4">
                  <InStock sku={sku} />
                  <div className="grid gap-1.5">
                    <Label htmlFor={`quantity-${sku}`}>Quantity</Label>
                    <Input
                      id={`quantity-${sku}`}
                      type="number"
                      min={0}
                      max={10}
                      aria-label={`Quantity of ${sku}`}
                      className="w-20"
                      value={quantities[sku] ?? 0}
                      onChange={(event) => setQuantities({ ...quantities, [sku]: Number(event.target.value) })}
                    />
                  </div>
                </CardContent>
              </Card>
            </li>
          ))}
        </ul>
      </section>
      <Card className="lg:sticky lg:top-20">
        <CardHeader>
          <CardTitle>Your order</CardTitle>
          <CardDescription>We email you when the order is confirmed or cancelled.</CardDescription>
        </CardHeader>
        <CardContent className="grid gap-4">
          <div className="grid gap-1.5">
            <Label htmlFor="email">Email</Label>
            <Input
              id="email"
              type="email"
              placeholder="you@example.com"
              value={email}
              onChange={(event) => setEmail(event.target.value)}
            />
          </div>
          <Button type="submit" size="lg" disabled={place.isPending}>
            Place order
          </Button>
          {place.error && (
            <Alert variant="destructive">
              <CircleAlert aria-hidden />
              <AlertDescription>{place.error.message}</AlertDescription>
            </Alert>
          )}
        </CardContent>
      </Card>
    </form>
  );
}

function InStock({ sku }: { sku: string }) {
  const stock = useQuery({
    queryKey: ["stock", sku],
    queryFn: () => inventoryApi.stock.$get({ query: { sku } }).then(body),
    retry: false,
  });
  const onHand = stock.data?.onHand;
  return (
    <Badge variant={onHand === 0 ? "destructive" : "secondary"}>
      {onHand === undefined ? "Stock unknown" : `${onHand} in stock`}
    </Badge>
  );
}
