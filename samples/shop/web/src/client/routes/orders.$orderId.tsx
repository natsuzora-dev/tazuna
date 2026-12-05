import { useMutation, useQuery, useQueryClient } from "@tanstack/react-query";
import { createFileRoute } from "@tanstack/react-router";
import { CircleAlert, Clock } from "lucide-react";
import { Alert, AlertDescription } from "@/components/ui/alert";
import { Badge } from "@/components/ui/badge";
import { Button } from "@/components/ui/button";
import { Card, CardContent, CardDescription, CardFooter, CardHeader, CardTitle } from "@/components/ui/card";
import { body, money, ordersApi } from "../api.ts";

export const Route = createFileRoute("/orders/$orderId")({ component: OrderPage });

const statuses = {
  awaiting_stock: { label: "Waiting for stock", variant: "secondary" },
  awaiting_payment: { label: "Waiting for payment", variant: "secondary" },
  confirmed: { label: "Confirmed", variant: "default" },
  cancelled: { label: "Cancelled", variant: "destructive" },
} as const;

const reasonLabels = {
  customer: "you cancelled it",
  out_of_stock: "a product is out of stock",
  payment_failed: "the payment failed",
  payment_timeout: "it was not paid in time",
} as const;

const isOpen = (status: keyof typeof statuses | undefined) =>
  status === "awaiting_stock" || status === "awaiting_payment";

function OrderPage() {
  const { orderId } = Route.useParams();
  const queryClient = useQueryClient();
  const order = useQuery({
    queryKey: ["order", orderId],
    queryFn: () => ordersApi.orders[":id"].$get({ param: { id: orderId } }).then(body),
    refetchInterval: (query) => (isOpen(query.state.data?.status) ? 1000 : false),
  });
  const cancel = useMutation({
    mutationFn: () => ordersApi.orders[":id"].cancel.$post({ param: { id: orderId } }).then((r) => r.ok),
    onSettled: () => queryClient.invalidateQueries({ queryKey: ["order", orderId] }),
  });

  if (!order.data) {
    return order.error ? (
      <Alert variant="destructive" className="mx-auto max-w-lg">
        <CircleAlert aria-hidden />
        <AlertDescription>{order.error.message}</AlertDescription>
      </Alert>
    ) : (
      <p className="text-center text-sm text-muted-foreground">Loading…</p>
    );
  }
  const { status, total, lines, payBy } = order.data;
  const open = isOpen(status);

  return (
    <Card className="mx-auto max-w-lg">
      <CardHeader>
        <CardTitle className="text-xl">
          <h1>Order {orderId.slice(0, 8)}</h1>
        </CardTitle>
        <CardDescription role="status" className="flex flex-wrap items-center gap-2">
          <Badge variant={statuses[status].variant}>{statuses[status].label}</Badge>
          {order.data.status === "cancelled" && <span>{` because ${reasonLabels[order.data.cancelReason]}`}</span>}
        </CardDescription>
      </CardHeader>
      <CardContent className="grid gap-4">
        <ul className="divide-y rounded-lg border">
          {lines.map((line) => (
            <li key={line.position} className="flex justify-between px-3 py-2">
              <span className="font-medium">{line.sku}</span>
              <span className="text-muted-foreground">× {line.quantity}</span>
            </li>
          ))}
        </ul>
        <div className="flex items-baseline justify-between">
          <span className="text-muted-foreground">Total</span>
          <span className="text-lg font-semibold">{money(total)}</span>
        </div>
        {open && (
          <p className="flex items-center gap-2 text-muted-foreground">
            <Clock className="size-4" aria-hidden />
            Pay by {new Date(payBy).toLocaleTimeString("en-US", { timeZone: "UTC" })} UTC
          </p>
        )}
      </CardContent>
      {open && (
        <CardFooter className="justify-end">
          <Button variant="destructive" onClick={() => cancel.mutate()} disabled={cancel.isPending}>
            Cancel order
          </Button>
        </CardFooter>
      )}
    </Card>
  );
}
